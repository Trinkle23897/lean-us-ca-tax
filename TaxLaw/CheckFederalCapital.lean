import TaxLaw.StatutoryCheck
import TaxLaw.History
import TaxLaw.GainsLedger

namespace TaxLaw.CheckFederalCapital
open Lean StatutoryCheck

open California (Date)
open TaxCode.Individual (Filing)

/-- Use the recipient's taxable capital schedule. §1212(a)(1) amounts
    are separated from every other entry for the §1222(10) adjustment. -/
inductive Recipient where
  | corporation (carry1212a1Cents : Nat)
  | individual (status : Filing)
  | estateOrTrust
  | otherNoncorporate
  deriving Repr, ToJson, FromJson

def Recipient.cap : Recipient → Nat
  | .corporation _ => 0
  | .individual .mfs => 150000
  | _ => 300000

def Recipient.carry : Recipient → Nat
  | .corporation old => old
  | _ => 0

/-- Entries are individual, not netted, except where law supplies a
    single short- or long-term item. Use dated only for an uninterrupted
    ordinary holding period. The signed adjustment is Form 8949(g). -/
inductive Entry where
  | dated (bought sold : Date) (proceedsCents basisCents : Nat) (adjustmentCents : Int)
  | shortEntry (recognizedCents : Int)
  | longEntry (recognizedCents : Int)
  | noncapital
  deriving Repr, ToJson, FromJson

def Entry.valid : Entry → Bool
  | .dated b d .. => b.valid && d.valid2025 && b.stamp ≤ d.stamp
  | _ => true

def Entry.amount : Entry → Int
  | .dated _ _ p b adj => (p : Int) - b + adj
  | .shortEntry n | .longEntry n => n
  | .noncapital => 0

def Entry.long : Entry → Bool
  | .dated b d .. => Markets.laterYear b d
  | .longEntry _ => true
  | _ => false

structure Books where
  recipient : Recipient
  entries : List Entry
  deriving Repr, ToJson, FromJson

structure Totals where
  shortGains : Nat := 0
  shortLosses : Nat := 0
  longGains : Nat := 0
  longLosses : Nat := 0
  deriving DecidableEq, Repr, ToJson

def post (r : Entry) (a : Totals) : Totals :=
  if r.long then
    {a with longGains := r.amount.toNat + a.longGains, longLosses := (-r.amount).toNat + a.longLosses}
  else
    {a with shortGains := r.amount.toNat + a.shortGains, shortLosses := (-r.amount).toNat + a.shortLosses}

def book (x : Books) := x.entries.foldr post {shortLosses := x.recipient.carry}

/-- §§1222(1)–(4). Subtotals specified by selection and unsigned sums. -/
def fourColumns (es : List Entry) (old : Nat) : Totals :=
  let st := es.filter (fun e => !e.long)
  let lt := es.filter Entry.long
  let gains := fun ys : List Entry => (ys.map (fun e => e.amount.toNat)).sum
  let losses := fun ys : List Entry => (ys.map (fun e => (-e.amount).toNat)).sum
  ⟨gains st, losses st + old, gains lt, losses lt⟩

theorem ledger_exact (es : List Entry) (old : Nat) :
    es.foldr post {shortLosses := old} = fourColumns es old := by
  induction es with
  | nil => simp [fourColumns]
  | cons r rs ih =>
    simp only [List.foldr_cons, ih]
    cases h : r.long <;> simp [post, fourColumns, h, Nat.add_assoc]

def ceiling (who : Recipient) (g l : Nat) := min l (g + who.cap)

def statute1211 (who : Recipient) (g l : Nat) :=
  if l ≤ g then l else
    match who with
    | .corporation _ => g
    | .individual s => g + min (l - g) (if s = .mfs then 150000 else 300000)
    | _ => g + min (l - g) 300000

theorem annual_limit (who : Recipient) (g l : Nat) :
    ceiling who g l = statute1211 who g l := by
  cases who with
  | individual s => cases s <;> simp [ceiling, Recipient.cap, statute1211] <;> split <;> omega
  | corporation _ | estateOrTrust | otherNoncorporate => simp [ceiling, Recipient.cap, statute1211] <;> split <;> omega

theorem original_individual_dollars (f : Filing) (gain loss : Nat) :
    ceiling (.individual f) (100*gain) (100*loss) =
      100*History.deductible false (f == .mfs) gain loss := by
  cases f <;> simp [ceiling, Recipient.cap, History.deductible] <;> omega

/-- All amounts in the report are cents. -/
structure Annual where
  gross : Totals
  allowedLoss1211 : Nat
  againstOtherIncome : Nat
  netShortGain : Nat
  netShortLoss : Nat
  netLongGain : Nat
  netLongLoss : Nat
  capitalGainNetIncome : Nat
  netCapitalLoss : Nat
  netCapitalGain : Nat
  deriving DecidableEq, Repr, ToJson

def net (who : Recipient) (a : Totals) : Annual :=
  let s := (a.shortGains : Int) - a.shortLosses
  let l := (a.longGains : Int) - a.longLosses
  let deducted := ceiling who (a.shortGains + a.longGains) (a.shortLosses + a.longLosses)
  ⟨a, deducted, min who.cap (-(s+l)).toNat, s.toNat, (-s).toNat, l.toNat, (-l).toNat,
   (s+l).toNat, (-(s+l) - who.carry - who.cap).toNat, (l + min 0 s).toNat⟩

/-- §1222(5)–(11), in order, on separate gain and loss columns.
    Compute paragraph (10) on the year excluding §1212(a)(1) losses. -/
def statute1222 (who : Recipient) (a : Totals) : Annual :=
  let gains := a.shortGains+a.longGains
  let losses := a.shortLosses+a.longLosses
  let fresh := losses-who.carry
  let deduction := statute1211 who gains losses
  ⟨a, deduction, deduction-gains,
   a.shortGains-a.shortLosses, a.shortLosses-a.shortGains, a.longGains-a.longLosses,
   a.longLosses-a.longGains, gains-losses, fresh-statute1211 who gains fresh,
   (a.longGains-a.longLosses)-(a.shortLosses-a.shortGains)⟩

theorem netting_exact (w : Recipient) (a : Totals) : net w a = statute1222 w a := by
  simp only [net, statute1222, ← annual_limit, ceiling, Annual.mk.injEq, true_and]
  omega

def datesNeeded := "Ordinary acquisition and 2025 sale dates or the separate statutory short/long entries"

def run (x : Books) : Outcome Annual :=
  if !x.entries.all Entry.valid then .needs datesNeeded
  else if x.recipient.cap == 150000 then .special (net x.recipient (book x))
  else .ordinary (net x.recipient (book x))

def law (x : Books) (y : Outcome Annual) : Prop :=
  let a := statute1222 x.recipient (fourColumns x.entries x.recipient.carry)
  (¬(∀ r ∈ x.entries, r.valid = true) ∧ y = .needs datesNeeded) ∨
  ((∀ r ∈ x.entries, r.valid = true) ∧
    ((x.recipient = .individual .mfs ∧ y = .special a) ∨
     (x.recipient ≠ .individual .mfs ∧ y = .ordinary a)))

theorem agrees (x : Books) (y : Outcome Annual) : run x = y ↔ law x y := by
  have sep : x.recipient.cap = 150000 ↔ x.recipient = .individual .mfs := by
    cases x.recipient with
    | individual f => cases f <;> simp [Recipient.cap]
    | corporation _ | estateOrTrust | otherNoncorporate => simp [Recipient.cap]
  simp only [run, law, book, ledger_exact, netting_exact, beq_iff_eq, sep, ← List.all_eq_true]
  grind

def worked : Books := ⟨.individual .mfs,
  [.dated ⟨2024,4,3⟩ ⟨2025,4,3⟩ 850000 1050000 20000,
   .dated ⟨2024,4,3⟩ ⟨2025,4,4⟩ 410000 400000 0]⟩

theorem separate_and_prior_corporate_losses :
    run worked = .special ⟨⟨0,180000,10000,0⟩,160000,150000,0,180000,10000,0,0,20000,0⟩ ∧
    (net (.corporation 120000) ⟨0,190000,50000,0⟩).netCapitalLoss = 20000 := by decide +kernel

def capital : Rule := rule law run agrees worked

end TaxLaw.CheckFederalCapital

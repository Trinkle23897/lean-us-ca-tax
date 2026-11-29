import TaxLaw.MoneyLevy
namespace TaxLaw.Withheld
open SourceReading Lean California

inductive AssetKind where
  | coveredDebt | statutoryEarnings | depositAccount
  deriving Repr, BEq, DecidableEq, ToJson, FromJson
structure Due where
  date : Date
  kind : AssetKind
  dollars : Nat
  deriving Repr, ToJson, FromJson
structure Continuous where
  serviceProperIncludingElectronicConsent : Bool
  obligationOfNaturalPerson : Bool
  received : Date
  withdrawnBeforePaymentOn : Option Date
  statedDollars : Nat
  due : List Due
  failedTimelyTransmissionCents : Nat
  deriving Repr, ToJson, FromJson

def expiry (v : Continuous) := ISO.afterMonths v.received 12
def openWindow (v : Continuous) (p : Due) :=
  v.received.stamp ≤ p.date.stamp && p.date.stamp < (expiry v).stamp &&
  !v.withdrawnBeforePaymentOn.any (fun w => w.stamp ≤ p.date.stamp)
def levyCents (v : Continuous) (balance : Nat) (p : Due) :=
  if decide (p.kind = .coveredDebt) && openWindow v p then
     min balance (p.dollars*(if v.obligationOfNaturalPerson then 25 else 100))
  else 0
def applied (v : Continuous) (balance : Nat) : List Due → List Nat
  | [] => []
  | p::ps =>
    let hold := levyCents v balance p
    hold :: applied v (balance-hold) ps
theorem payment_ceiling (v : Continuous) (p : Due) (b : Nat) :
    levyCents v b p ≤ b ∧ (p.kind ≠ .coveredDebt → levyCents v b p = 0) := by
  dsimp only [levyCents]
  split
  · rename_i h
    have : p.kind = .coveredDebt := by simpa using (Bool.and_eq_true_iff.mp h).1
    exact ⟨Nat.min_le_left _ _,fun ne => False.elim (ne this)⟩
  · simp
theorem all_payments_cap (v : Continuous) (due : List Due) (b : Nat) :
    (applied v b due).sum ≤ b := by
  induction due generalizing b with
  | nil => simp [applied]
  | cons p ps ih =>
    have a := (payment_ceiling v p b).1
    have c := ih (b-levyCents v b p)
    simp only [applied,List.sum_cons]
    omega

structure Attachments where
  expiry : Date
  perPaymentCents : List Nat
  requiredCents : Nat
  remainingForLevyCents : Nat
  thirdPartyExposureCents : Nat
  deriving Repr, ToJson
def continueOrder (v : Continuous) : Attachments :=
  let a := applied v (100*v.statedDollars) v.due
  ⟨expiry v,a,a.sum,100*v.statedDollars-a.sum,v.failedTimelyTransmissionCents⟩
def continuous : Article "CA:18671" :=
  ⟨direct Continuous.serviceProperIncludingElectronicConsent continueOrder⟩
-- The special depository limit in §18670(d) must be applied first.
def afterNotice : Article "CA:18672" :=
  ⟨direct (fun f : Bool × Nat × Nat => f.1) (fun (_,required,transmitted) => required-transmitted)⟩

def attach (x : Continuous) : Except String Attachments := do
  let mut previous := x.received.stamp
  if !x.serviceProperIncludingElectronicConsent || !x.received.valid ||
    !(expiry x).valid || x.withdrawnBeforePaymentOn.any (fun w => !w.valid || w.stamp < previous) then
    throw "Requires a section 18671 order effective on receipt, one verified anniversary, no superseding provisions."
  for p in x.due do
    if !p.date.valid || p.date.stamp < previous then
      throw "Payments must be in due date order. Enter debts already due at receipt on the receipt date."
    previous := p.date.stamp
  let z := continueOrder x
  if x.failedTimelyTransmissionCents > z.requiredCents then
    throw "Transmission failure cannot exceed the amount required to be held."
  return z

def contractor (person : Bool) (withdraw := false) : Continuous :=
  ⟨true,person,⟨2025,1,15⟩,if withdraw then some ⟨2025,6,20⟩ else none,4200,
     [⟨⟨2025,1,15⟩,.coveredDebt,4000⟩,⟨⟨2025,4,19⟩,.statutoryEarnings,10000⟩,
      ⟨⟨2025,6,19⟩,.depositAccount,12000⟩,⟨⟨2025,6,20⟩,.coveredDebt,8000⟩,
      ⟨⟨2026,1,15⟩,.coveredDebt,8000⟩],1000⟩
end TaxLaw.Withheld

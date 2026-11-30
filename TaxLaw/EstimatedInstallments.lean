import TaxLaw.EstimateFees

namespace TaxLaw.IncomeDeductionsLaw
open Lean Payments

/-- Schedule AI, Form 2210 and Part III of FTB 5805. Each tax input is
    recomputed on annualized income for a year-to-date period. The target
    is cumulative, in cents, rounded up to the first sufficient cent. -/
def targets (loc : Place) (tax : Four) : Four :=
  match loc with
  | .federal => ⟨(45*tax.first+1)/2,45*tax.second,(135*tax.third+1)/2,90*tax.last⟩
  | .california => ⟨27*tax.first,63*tax.second,63*tax.third,90*tax.last⟩

def nextTotal (earlier ceiling target : Nat) := max earlier (min ceiling target)

theorem smaller_after_recapture (earlier ceiling target : Nat) :
    nextTotal earlier ceiling target - earlier =
      min (ceiling-earlier) (target-earlier) := by
  unfold nextTotal
  omega

def season (regular cumulative : Four) : Four :=
  let a := min regular.first cumulative.first
  let b := nextTotal a (regular.first+regular.second) cumulative.second
  let c := nextTotal b (regular.first+regular.second+regular.third) cumulative.third
  let d := nextTotal c regular.sum cumulative.last
  ⟨a,b-a,c-b,d-c⟩

theorem annual_recapture (q y : Four) (last : q.sum ≤ y.last) :
    (season q y).sum = q.sum ∧
    (season q y).first+(season q y).second ≤ q.first+q.second := by
  simp only [season, Four.sum, nextTotal] at *
  omega

theorem third_installment_can_recapture :
    let c := installments .california 900000
    let y := season c (targets .california ⟨0,0,10000,10000⟩)
    c.third=0 ∧ y=⟨0,0,630000,270000⟩ ∧ y.sum=c.sum := by decide +kernel

def stateMillions (sep : Bool) (agi : Int) :=
  decide (agi ≥ if sep then 500000 else 1000000)

/-- The exact two-thirds statutory threshold. Forms may round the
    multiplier in printed worksheets. High prior AGI does not impose 110%. -/
def farmerAnnual (loc : Place) (sep : Bool) (agi : Int) (tax : Nat) (p : Option Prior) :=
  let now := (200*tax+2)/3
  match p with
  | none => now
  | some y =>
    if y.filed && y.yearOfTwelveMonths && !(loc == Place.california && stateMillions sep agi)
    then min now (100*y.taxAfterCredits) else now

def qualifiedHarvest (gross farmFish : Nat) : Bool :=
  gross > 0 && farmFish ≤ gross && 3*farmFish ≥ 2*gross

theorem harvest_edge : qualifiedHarvest 90000 60000 ∧ ¬qualifiedHarvest 90000 59999 :=
  by decide +kernel

def fromThree (n : Nat) : Four :=
  let q := installments .federal n
  ⟨0,q.first+q.second,q.third,q.last⟩

def asFour (q : Four) := [q.first,q.second,q.third,q.last]

/-- Separately justified wage and other withholding methods. Actual
    withholding must account for every dollar of that category. -/
structure WithholdingDates where
  wages : Nat
  actualWages : Option (List SALT.Deposit)
  actualOther : Option (List SALT.Deposit)
  deriving Repr, ToJson, FromJson

def heldEvents (loc : Place) (n : Nat) (dates : Option (List SALT.Deposit)) :
    Option (List Additions.Event) := do
  let some xs := dates | return Additions.nominal (installments loc (100*n))
  guard ((xs.map SALT.Deposit.amount).sum == n &&
    xs.all (fun p => p.on.valid && p.on.year == 2025))
  return xs.map fun x => ⟨x.on,100*x.amount⟩

def withEvents (loc : Place) (held : Nat) (split : Option WithholdingDates) :
    Option (List Additions.Event) := do
  let some x := split | return Additions.nominal (installments loc (100*held))
  guard (x.wages ≤ held)
  let wage ← heldEvents loc x.wages x.actualWages
  let other ← heldEvents loc (held-x.wages) x.actualOther
  return wage ++ other

structure PeriodElection where
  annualTaxDollars : Option Four
  withholding : Option WithholdingDates
  /-- If supplied, the return was filed and the entire positive balance
      was paid on this date. Separate deposits in the ledger exclude it. -/
  filedAndSettled : Option Date
  deriving Repr, ToJson, FromJson

def regularElection : PeriodElection := ⟨none,none,none⟩

def regularDues (loc : Place) (s : Settlement) (choice : Option Four) : Option Four := do
  let ordinary := installments loc s.requiredCentsBeforeWithholding
  let some year := choice | return ordinary
  guard (year.last == s.penaltyBaseDollars && s.requiredCentsBeforeWithholding ≤ 90*year.last)
  return season ordinary (targets loc year)

/-- The statutory January 31 falls on a Saturday in 2026. -/
def early2025 (harvest : Bool) (filedAndPaid : Option Date) : Bool :=
  filedAndPaid.any fun d =>
    d.valid && d.year == 2026 && d.stamp ≤ (if harvest then 20260302 else 20260202)

structure DatedPenalty where
  taxBaseDollars : Nat
  dueCents : Four
  lastExcused : Bool
  byPeriodCents : List Nat
  onceRoundedCents : Nat
  returnBalanceDollars : Int
  deriving Repr, ToJson, DecidableEq

def penaltyByDate (loc : Place) (s : Settlement) (held : Nat) (deposited : List SALT.Deposit)
    (q : PeriodElection) : Option DatedPenalty := do
  guard (deposited.all fun p => p.on.valid && 20250101 ≤ p.on.stamp &&
    p.on.stamp ≤ 20260415 && q.filedAndSettled.all (fun d => p.on.stamp ≤ d.stamp))
  guard (q.filedAndSettled.all fun d => d.valid && d.year == 2026 && d.stamp ≤ 20260415)
  let due ← regularDues loc s q.annualTaxDollars
  let deemed ← withEvents loc held q.withholding
  let paid := deposited.map fun p => Additions.Event.mk p.on (100*p.amount)
  let final := q.filedAndSettled.toList.map fun d => Additions.Event.mk d (100*s.balanceDueDollars)
  let events := SortedBy.oldest (·.day.stamp) (deemed ++ paid ++ final)
  let waived := early2025 false q.filedAndSettled
  let penalized := if waived then {due with last:=0} else due
  let charges := Additions.byQuarter (loc == .federal) events 0 (Additions.nominal penalized)
  return ⟨s.penaltyBaseDollars,due,waived,charges.map Additions.penaltyCents,
    Additions.penaltyCents charges.sum,(s.balanceDueDollars:Int)-s.refundDollars⟩

theorem first_payment_untouched (q : Four) (events : List Additions.Event) (us : Bool) :
    (Additions.byQuarter us events 0 (Additions.nominal {q with last:=0})).take 3 =
    (Additions.byQuarter us events 0 (Additions.nominal q)).take 3 := rfl
end TaxLaw.IncomeDeductionsLaw

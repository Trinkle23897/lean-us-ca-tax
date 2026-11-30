import TaxLaw.EstimatedInstallments
import TaxLaw.ReadingEveryParagraph

namespace TaxLaw.IncomeDeductionsLaw
open Lean Payments
open ReturnsAndCollectionLaw (resolve permits prescribed_effect Resolution)

/-- The SALT ledger supplies state withholding and all state estimates.
    Form bases, including other taxes and refundable credits, must agree
    with 2210 and 5805. No special calendars, accelerated years or waivers. -/
structure TwoEstimates where
  resident : Personal.Input
  priorUS : Option Prior
  priorState : Option Prior
  heldUS : Nat
  depositsUS : List SALT.Deposit
  interest453A : Nat
  federal : PeriodElection
  state : PeriodElection
  ordinaryDatesNoWaiverAndBothFormBasesVerified : Bool
  deriving Repr, ToJson, FromJson

structure PenaltiesBoth where
  federal : DatedPenalty
  california : DatedPenalty
  combinedCents : Nat
  deriving Repr, ToJson, DecidableEq

def taxesBeforeEstimates (x : TwoEstimates) : Option Both := do
  guard x.ordinaryDatesNoWaiverAndBothFormBasesVerified
  let r ← (Personal.calculate x.resident).toOption
  let p := Additions.deposits x.priorUS x.heldUS x.depositsUS
  (reconcile x.resident r ⟨p,Additions.deposits x.priorState 0 [],x.interest453A⟩).toOption

def annualPaymentBoth (x : TwoEstimates) : Option PenaltiesBoth := do
  let ledger ← x.resident.localTaxes?
  let s ← taxesBeforeEstimates x
  let f ← penaltyByDate .federal s.federal x.heldUS x.depositsUS x.federal
  let c ← penaltyByDate .california s.california ledger.caWithholding (SALT.estimates ledger) x.state
  return ⟨f,c,f.onceRoundedCents+c.onceRoundedCents⟩

theorem return_uses_assessed_amounts (x : TwoEstimates) (r : PenaltiesBoth)
    (h : annualPaymentBoth x = some r) :
    r.combinedCents=r.federal.onceRoundedCents+r.california.onceRoundedCents := by
  simp [annualPaymentBoth,Option.bind_eq_some_iff] at h
  rcases h with ⟨_,_,_,_,_,_,_,_,rfl⟩
  rfl

/-- A narrowly supported Schedule AI generated from events. Positive
    ordinary long-term stock gains, ratable salary, standard deduction,
    resident single age 35, no other income, credits or AMT preferences.
    Quote from both returns for months 1–3, 1–5, 1–8 and 1–12. -/
structure DatedGain where
  recognized : Date
  ordinaryLongTermProfitDollars : Nat
  deriving Repr, ToJson, FromJson

structure YearOfSales where
  regularMonthlyWages : Nat
  wageWithholdingUS : Nat
  wageWithholdingCA : Nat
  trades : List DatedGain
  estimatesUS : List SALT.Deposit
  estimatesCA : List SALT.Deposit
  priorUS : Option Prior
  priorCA : Option Prior
  useScheduleAI : Bool
  usePartIII : Bool
  ordinarySingleCaseAndSameBasisVerified : Bool
  deriving Repr, ToJson, FromJson

def gainThrough (xs : List DatedGain) (month : Nat) :=
  ((xs.filter (fun t => t.recognized.month ≤ month)).map DatedGain.ordinaryLongTermProfitDollars).sum

def annualSalesCase (q : YearOfSales) (months : Nat) : Option TwoEstimates := do
  let numerator := 12 * gainThrough q.trades months
  guard (months > 0 && numerator % months == 0)
  let wages := 12*q.regularMonthlyWages
  let h : TaxCode.Individual.Household :=
    { filing := .single, head := {age := 35}, wages := wages, longTermGains := numerator/months }
  let ledger := SALT.Ledger.mk true q.wageWithholdingCA q.estimatesCA 0 0 none .income 0 0 none 0
  let base := {Cases.baseline.base with household := h, federalItemize := some false, californiaItemize := some false}
  let x : Personal.Input := {base := base, localTaxes? := some ledger}
  return ⟨x,q.priorUS,q.priorCA,q.wageWithholdingUS,q.estimatesUS,0,regularElection,regularElection,true⟩

def periodTaxes (q : YearOfSales) (month : Nat) : Option (Nat × Nat) := do
  let x ← annualSalesCase q month
  let v ← taxesBeforeEstimates x
  return (v.federal.penaltyBaseDollars,v.california.penaltyBaseDollars)

def annualizedSales (q : YearOfSales) : Option TwoEstimates := do
  guard (q.ordinarySingleCaseAndSameBasisVerified && q.regularMonthlyWages*12 ≥ 50000 &&
    q.regularMonthlyWages*12 ≤ 176100 &&
    q.wageWithholdingUS+q.wageWithholdingCA ≤ 12*q.regularMonthlyWages &&
    q.trades.all (fun t => t.recognized.valid && t.recognized.year == 2025))
  let term ← annualSalesCase q 12
  if !q.useScheduleAI && !q.usePartIII then return term
  let march ← periodTaxes q 3
  let may ← periodTaxes q 5
  let august ← periodTaxes q 8
  let december ← periodTaxes q 12
  let select := fun (pick : Nat × Nat → Nat) (applyAI : Bool) =>
    if applyAI then some (Four.mk (pick march) (pick may) (pick august) (pick december)) else none
  return {term with
    federal := {term.federal with annualTaxDollars := select Prod.fst q.useScheduleAI}
    state := {term.state with annualTaxDollars := select Prod.snd q.usePartIII}}

inductive PaymentMethod where
  | annualReturns (facts : TwoEstimates)
  | datedGains (year : YearOfSales)
  deriving Repr, FromJson, ToJson

def computePeriods : PaymentMethod → Option PenaltiesBoth
  | .annualReturns x => annualPaymentBoth x
  | .datedGains x => (annualizedSales x).bind annualPaymentBoth

def penaltyBothRule (k : String) (x : PaymentMethod) : Option (Resolution PenaltiesBoth) := do
  guard (["US:6654","19136","19136.1","19136.3"].contains k)
  let v ← computePeriods x
  return .onlyWhen true v v

theorem penaltyBoth_cases (k : String) (x : PaymentMethod) (v : PenaltiesBoth) :
    resolve (penaltyBothRule k) x = some v ↔ permits (penaltyBothRule k) x v :=
  prescribed_effect _ _ _

def sameGains (month : Nat) (annual : Bool) : YearOfSales :=
  ⟨6000,8000,2800,[⟨⟨2025,month,18⟩,400000⟩], [⟨⟨2026,1,15⟩,80000⟩],
   [⟨⟨2026,1,15⟩,40000⟩],none,none,annual,annual,true⟩
def summarizeSales (month : Nat) (annual : Bool) :=
  (computePeriods (.datedGains (sameGains month annual))).map fun x =>
    (x.federal.taxBaseDollars,x.california.taxBaseDollars,x.federal.onceRoundedCents,
      x.california.onceRoundedCents)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem timing_and_method :
    summarizeSales 8 true = some (77631,40957,108565,55786) ∧
    summarizeSales 10 true = some (77631,40957,0,0) ∧
    summarizeSales 10 false = some (77631,40957,181239,112496) :=
  by decide +kernel
end TaxLaw.IncomeDeductionsLaw

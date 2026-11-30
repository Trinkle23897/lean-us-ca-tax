import TaxLaw.EstimateProtection
import TaxLaw.WithheldAnnualCredit

namespace TaxLaw.IncomeDeductionsLaw
open Lean
open BusinessCreditsLaw (WithholdingLedger credit31Amounts withheldPeriod payrollExcessPosted wageYear2025)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Amounts come from §31. Under §6654(g)(2) the taxpayer can prove
    the dates of just one of the two classes. The default is ratable.
    Special payroll-credit dates require separate evidence. -/
structure WithheldYear where
  ledger : WithholdingLedger
  proveWageDates : Bool
  proveOtherDates : Bool
  excessSocialSecurityDates : List SALT.Deposit
  deriving Repr, ToJson, FromJson

def actualSourceDates (q : WithheldYear) (wages : Bool) : Option (List SALT.Deposit) := do
  let x := q.ledger
  let posted := x.payments.filter fun p =>
    (p.source == .wage3402) == wages && withheldPeriod x p == some x.selectedStart.stamp
  -- Keep exact posted dollars. Rounding each check independently can
  -- change the annual total. A finer-grained ledger needs review.
  guard (posted.all (fun p => p.creditCents % 100 == 0))
  let ordinary := posted.map (fun p => SALT.Deposit.mk p.withheld (p.creditCents / 100))
  if !wages then return ordinary
  guard (100 * (q.excessSocialSecurityDates.map SALT.Deposit.amount).sum == payrollExcessPosted x)
  return ordinary ++ q.excessSocialSecurityDates

structure PostedCredits where
  wages : Nat
  other : Nat
  dates : WithholdingDates
  deriving Repr

def periodCredits (q : WithheldYear) : Option PostedCredits := do
  let x := q.ledger
  guard (x.selectedStart.stamp == 20250101 && (x.starts.filter (·.year == 2025)).length == 1)
  let (w,n) ← credit31Amounts x
  let wages ← if q.proveWageDates then some <$> actualSourceDates q true else pure none
  let other ← if q.proveOtherDates then some <$> actualSourceDates q false else pure none
  let d := WithholdingDates.mk w wages other
  guard (withEvents .federal (w+n) (some d)).isSome
  return ⟨w,n,d⟩

def amountsAfter31 (a : Components6654) (p : PostedCredits) : Components6654 :=
  {a with wageCredit31 := p.wages, otherCredit31 := p.other}

theorem credit_is_a_payment (a : Components6654) (p : PostedCredits) :
    beforeWithholding (amountsAfter31 a p) = beforeWithholding a ∧
    credit31 (amountsAfter31 a p) = p.wages+p.other := ⟨rfl,rfl⟩

inductive SourceAndPeriods where
  | federal (x : FullTaxYear) (paid : WithheldYear)
  | resident (income : PaymentMethod) (paid : WithheldYear)
  deriving Repr, ToJson, FromJson

structure PostedPenalty where
  wageDollars : Nat
  otherDollars : Nat
  federal : DatedPenalty
  federalAfterReliefCents : Nat
  california : Option DatedPenalty
  deriving Repr, DecidableEq, ToJson

def reconcileHeld (old posted : Nat) : Bool := old == 0 || old == posted

def withheldAssessment : SourceAndPeriods → Option PostedPenalty
  | .federal x paid => do
    let p ← periodCredits paid
    guard (x.election.withholding.isNone && reconcileHeld x.amounts.wageCredit31 p.wages &&
      reconcileHeld x.amounts.otherCredit31 p.other)
    let elect := {x.election with withholding := some p.dates}
    let v ← regularPenalty6654 {x with amounts := amountsAfter31 x.amounts p, election := elect}
    return ⟨p.wages,p.other,v,netCharge v.onceRoundedCents x.relief,none⟩
  | .resident income paid => do
    let p ← periodCredits paid
    let x ← match income with
      | .annualReturns r => some r
      | .datedGains y => annualizedSales y
    guard (x.federal.withholding.isNone && reconcileHeld x.heldUS (p.wages+p.other))
    let elect := {x.federal with withholding := some p.dates}
    let v ← annualPaymentBoth {x with heldUS := p.wages+p.other, federal := elect}
    return ⟨p.wages,p.other,v.federal,v.federal.onceRoundedCents,some v.california⟩

def postedPenaltyRule (k : String) (q : SourceAndPeriods) : Option (Resolution PostedPenalty) := do
  guard (k == "US:6654")
  let v ← withheldAssessment q
  return .onlyWhen true v v

theorem postedPenalty_cases (k : String) (q : SourceAndPeriods) (v : PostedPenalty) :
    resolve (postedPenaltyRule k) q = some v ↔ permits (postedPenaltyRule k) q v :=
  prescribed_effect _ _ _

def yearEndWithholding (actual : Bool) : SourceAndPeriods :=
  let date := California.Date.mk 2025 12 12
  let paid := {wageYear2025 with
    firstWorker2025 := none
    payments := [⟨.wage3402,date,date,800000⟩]}
  .resident (.datedGains (sameGains 10 true)) ⟨paid,actual,false,[]⟩

def excessWithholding : SourceAndPeriods :=
  let x := {sampleYear with amounts := {sampleYear.amounts with wageCredit31 := 0}}
  .federal x ⟨wageYear2025,false,true,[]⟩

theorem payroll_credit_once :
    (withheldAssessment excessWithholding).map (fun r =>
      (r.wageDollars,r.otherDollars,r.federal.taxBaseDollars,r.federalAfterReliefCents)) =
        some (16760,1050,17880,0) ∧
    (periodCredits ⟨wageYear2025,true,true,[]⟩).isNone := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem december_wage_election :
    (withheldAssessment (yearEndWithholding true)).map (·.federalAfterReliefCents) = some 16023 ∧
    (withheldAssessment (yearEndWithholding false)).map (·.federalAfterReliefCents) = some 0 :=
  by decide +kernel
end TaxLaw.IncomeDeductionsLaw

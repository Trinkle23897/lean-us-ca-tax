import TaxLaw.CoveragePayment
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open EmployeePlan (CoveredMonth CoverageYear CoverageCost)
open California (Date)

/-- Continuing employers use actual prior months after the veterans and
    TRICARE exclusions. A new employer uses its documented projection. -/
structure EmployerOffers where
  payroll : CoverageYear
  usesNewEmployerEstimate : Bool := false
  predecessorIncluded : Bool := false
  tricareExcludedInSelectedMonth : Nat := 0
  veteransExcludedInSelectedMonth : Nat := 0
  currentFullTimeInWholeGroup : List Nat
  /-- Certified PTC or cost-sharing subsidies withdrawn, including advances.
      Second coordinate counts workers previously liable under (b). -/
  subsidiesDisallowed : List (Nat × Nat) := List.replicate 12 (0,0)
  inspectMonth : Nat := 1
  firstProposalLetter : Option Date := none
  priorAssessmentPaidInFull : Bool := false
  repaymentInterestCents : Nat := 0
  deriving Repr, ToJson, FromJson

def groupThirty (member employees : Nat) :=
  if employees==0 then 0 else (30*member+employees-1)/employees

namespace HealthEmployerInstances
deriving instance DecidableEq for EmployeePlan.CoveredMonth
end HealthEmployerInstances

structure ChargeToEmployer where
  original : CoverageCost
  afterDisallowance : CoverageCost
  corrections : List CoveredMonth
  minimumLetterResponseDate : Option Date
  repaymentWithInterestCents : Nat
  deriving Repr, DecidableEq, ToJson

def assessOffers (x : EmployerOffers) : Option ChargeToEmployer := do
  let year := x.payroll
  guard (year.thisMemberCurrent.length==12 && x.currentFullTimeInWholeGroup.length==12 &&
    x.subsidiesDisallowed.length==12 && x.firstProposalLetter.all Date.valid)
  let members ← (year.thisMemberCurrent.zip x.currentFullTimeInWholeGroup).mapM fun (m,count) => do
    guard (count≥m.subjectFullTime)
    return {m with allocatedShareOfThirty := groupThirty m.subjectFullTime count}
  let first ← (EmployeePlan.coverageAssessment {year with thisMemberCurrent := members}).toOption
  let months ← (members.zip x.subsidiesDisallowed).mapM fun (m,withdrawn) => do
    let (allSubsidies,assessed) := withdrawn
    guard (assessed≤allSubsidies && allSubsidies≤m.certifiedPTC &&
      assessed≤m.assessedForInsufficientOfferAfterAllSafeHarbors)
    return {m with
      certifiedPTC := m.certifiedPTC-allSubsidies,
      assessedForInsufficientOfferAfterAllSafeHarbors := m.assessedForInsufficientOfferAfterAllSafeHarbors-assessed}
  let current ← (EmployeePlan.coverageAssessment {year with thisMemberCurrent := months}).toOption
  let lower := first.totalEstimateCents-current.totalEstimateCents
  let refund := if x.priorAssessmentPaidInFull && lower>0 then lower+x.repaymentInterestCents else 0
  let letter := if current.isLarge then x.firstProposalLetter.map (California.Statute.plusDays 90) else none
  return ⟨first,current,months,letter,refund⟩

def offersRows (x : EmployerOffers) : TradeRows :=
  let result := assessOffers x
  let j := x.inspectMonth-1
  let months : List CoveredMonth := (result.map (·.corrections)).getD []
  let m := months[j]?.getD ⟨0,0,0,0,0⟩
  let q := x.payroll
  let ok := result.isSome && x.inspectMonth>0 && j<12
  let big := ok && EmployeePlan.large q
  let count := m.subjectFullTime
  let offered := EmployeePlan.enough m
  let a := big && !offered
  let b := big && offered
  let p := EmployeePlan.monthAmounts big m
  let subsidy := countIf big m.certifiedPTC
  let n := EmployeePlan.averagePeople q.entireGroupPrior
  let total := countIf ok n
  let seasonal := ok && EmployeePlan.seasonal q
  let adjusted := count-m.allocatedShareOfThirty
  let equivalents := EmployeePlan.equivalents120 (q.entireGroupPrior[j]?.getD ⟨0,[]⟩)
  let letter := result.bind (·.minimumLetterResponseDate)
  let indexed := [valueIf ok 2900,valueIf ok 4350]
  let charge := ratioIf big (p.1+p.2) 12
  [[traceIf (a && m.certifiedPTC>0) "Insufficient offer"],[countIf a m.offeredMECIncludingDependents],
   [subsidy],[ratioIf a p.1 12],[traceIf (b && m.certifiedPTC>0) "Evaluate affordability and minimum value"],
   [countIf b m.offeredMECIncludingDependents],[subsidy],[ratioIf b p.2 12],
   [ratioIf b (EmployeePlan.upper m) 12],[total],[ratioIf big 2900 12],
   [traceIf big "Applicable large employer"],[traceIf seasonal "Seasonal exception"],
   [countIf seasonal q.daysExceedingFifty],[traceIf seasonal "Seasonal overflow only"],
   [checkIf seasonal "Seasonal labor under DOL or holiday retail"],[total],[total],
   [countIf (ok && x.usesNewEmployerEstimate) n],[traceIf x.predecessorIncluded "Include predecessor"],
   [countIf big adjusted],[countIf a adjusted],[countIf b adjusted],[countIf big m.allocatedShareOfThirty],
   [ratioIf ok equivalents 120],
   [countIf ok (x.tricareExcludedInSelectedMonth+x.veteransExcludedInSelectedMonth)],
   [countIf ok x.tricareExcludedInSelectedMonth],[countIf ok x.veteransExcludedInSelectedMonth],[subsidy],
   [traceIf big "Include 36B"],[traceIf big "Include cost-sharing reduction"],[traceIf big "Include advances"],
   [countIf big count],[checkIf big "30 hours per week or regulatory monthly equivalent and measurement period"],
   indexed,[valueIf ok 2000,valueIf ok 3000],[ratioIf ok 4519093322 10000000000],indexed,
   [traceIf big "ACA definitions"],[charge,traceIf big "Nondeductible"],[charge],[charge],
   [ratioIf result.isSome ((result.map (·.repaymentWithInterestCents)).getD 0) 100],
   [dateIf letter.isSome (letter.getD ⟨0,0,0⟩)]]

def offerExample : EmployerOffers := {
  payroll := EmployeePlan.coverWorkers 120 6 1,currentFullTimeInWholeGroup := List.replicate 12 120,
  subsidiesDisallowed := List.replicate 12 (1,1),firstProposalLetter := some ⟨2026,1,31⟩,
  priorAssessmentPaidInFull := true}

theorem whole_group_allocation_rounds_up : groupThirty 55 120 = 14 := by decide +kernel

theorem last_subsidy_reversed :
    (assessOffers offerExample).map (fun c =>
      (c.original.totalEstimateCents,c.afterDisallowance.totalEstimateCents,c.repaymentWithInterestCents)) =
        some (11890000,0,11890000) := by decide +kernel

structure GroupHealthOutlay where
  expense : Nat
  largestParticipatingGroupPriorTypical : Nat
  statutoryHealthPlan : Bool
  noncompliant1862AgeOrESRD : Bool := false
  noncompliant1862Disability : Bool := false
  noncompliant1862ParagraphTwo : Bool := false
  deriving Repr, ToJson, FromJson

structure NonconformingPlans where
  governmentEmployer : Bool
  affiliatedLeasedAndControlledGroupIncluded : Bool
  contributed : List GroupHealthOutlay
  deriving Repr, ToJson, FromJson

def GroupHealthOutlay.nonconforming (p : GroupHealthOutlay) :=
  p.statutoryHealthPlan && (p.noncompliant1862AgeOrESRD || p.noncompliant1862ParagraphTwo ||
    (p.largestParticipatingGroupPriorTypical≥100 && p.noncompliant1862Disability))

def groupHealthExcise (x : NonconformingPlans) : Option Nat :=
  if x.governmentEmployer then some 0
  else if !x.affiliatedLeasedAndControlledGroupIncluded then none
  else if x.contributed.any (·.nonconforming) then
    some (25 * ((x.contributed.filter (·.statutoryHealthPlan)).map (·.expense)).sum)
  else some 0

def groupHealthRows (x : NonconformingPlans) : TradeRows :=
  let answer := groupHealthExcise x
  let plans := x.contributed.filter (·.statutoryHealthPlan)
  let large := countIf x.affiliatedLeasedAndControlledGroupIncluded
    (plans.filter (fun q => q.largestParticipatingGroupPriorTypical≥100)).length
  [[ratioIf answer.isSome (answer.getD 0 : Nat) 100],[countIf true plans.length],
   [valueIf true (plans.map (·.expense)).sum],[large],[large],[large],[large],
   [countIf answer.isSome (plans.filter (·.nonconforming)).length],
   [traceIf x.governmentEmployer "Government employer excluded"]]

def twoGroupPlans (size : Nat) : NonconformingPlans :=
  ⟨false,true,[⟨70000,size,true,false,true,false⟩,⟨30000,20,true,false,false,false⟩]⟩

theorem large_health_plan_all_expenses :
    groupHealthExcise (twoGroupPlans 99) = some 0 ∧
    groupHealthExcise (twoGroupPlans 100) = some 2500000 := by decide +kernel

end TaxLaw.BusinessCreditsLaw

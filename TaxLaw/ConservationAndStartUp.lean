import TaxLaw.ExemptionComponents
import TaxLaw.FarmingAndLandCosts
import TaxLaw.BusinessStartAndDisposal

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExpenseLaw (ActionOnLand)
open CompanyGroupLaw (StartupFacts)

inductive Event175 where
  | keep | disposedBeforeYearEnd | disposedAtYearEnd | death
  deriving Repr, BEq, ToJson, FromJson

structure Conservation175 where
  work : ActionOnLand
  firstEligibleYear : Bool := true
  continuingOrPermission : Bool := false
  farmLandOrRecovery : Bool := true
  excludedDepreciableDirect : Nat := 0
  excludedOtherDeduction : Nat := 0
  totalAssessedDistrict : Nat := 0
  totalChargedTaxpayer : Nat := 0
  assessmentPaid : Nat := 0
  yearsAfterPayment : Nat := 0
  event : Event175 := .keep
  deriving Repr, ToJson, FromJson

-- One payment cohort on district depreciable property. Use deductible
-- share (after the district-wide limit) in testing the $500 threshold.
def eligibleAssessment (x : Conservation175) :=
  min x.totalChargedTaxpayer (x.totalAssessedDistrict/10)

def qualifyingPayment175 (x : Conservation175) :=
  min x.assessmentPaid x.totalChargedTaxpayer * eligibleAssessment x / x.totalChargedTaxpayer

def spread175 (x : Conservation175) :=
  let paid := qualifyingPayment175 x
  if 10*paid>eligibleAssessment x+5000 then paid-eligibleAssessment x/10 else 0

-- Annual charge, sale basis. Allocate by cumulative difference to keep
-- the original dollars over nine years.
def annualAssessment175 (x : Conservation175) : Nat × Nat :=
  let n := x.yearsAfterPayment
  let s := spread175 x
  let earlier := s*(n-1)/9
  let now := s*n/9
  if n==0 then (qualifyingPayment175 x-s,0)
  else if n>9 then (0,0) else
    match x.event with
    | .keep => (now-earlier,0)
    | .disposedBeforeYearEnd => (0,s-earlier)
    | .disposedAtYearEnd => (now-earlier,s-now)
    | .death => (s-earlier,0)

def annualLand175 (x : Conservation175) : ActionOnLand :=
  {x.work with
    farmElectionLandAndCostEligible := x.work.farmElectionLandAndCostEligible &&
      (x.firstEligibleYear || x.continuingOrPermission) && x.farmLandOrRecovery
    newCosts := x.work.newCosts-x.excludedDepreciableDirect-x.excludedOtherDeduction+
      (annualAssessment175 x).1}

def lines175 (x : Conservation175) : List EstimateLine :=
  let s := annualLand175 x
  let r := ExpenseLaw.soilWork s
  let e := ExpenseLaw.qualifyingPlan s
  let t := metTest
  let pending := spread175 x>0 && x.yearsAfterPayment≥1 && x.yearsAfterPayment≤9
  [baseLine (e || s.carry>0) r.1,baseLine (e || s.carry>0) r.1 ++ baseLine (r.2>0) r.2,
   t e,baseLine e s.newCosts,baseLine (x.excludedDepreciableDirect>0) x.excludedDepreciableDirect,
   baseLine (x.excludedOtherDeduction>0) x.excludedOtherDeduction,
   baseLine (e && x.assessmentPaid>0) (qualifyingPayment175 x),t x.farmLandOrRecovery,
   t e,t (s.compliesWithUSPlan==some true),t (s.compliesWithUSPlan.isNone && s.compliesWithComparableStatePlan),
   t s.wetsDrainedOrFilledOrCenterPivot,t (e && x.firstEligibleYear),t (e && x.continuingOrPermission),
   taxLine e "Continue method unless consent granted.",baseLine (e && spread175 x>0) (spread175 x),
   baseLine (pending && (x.event== .disposedBeforeYearEnd || x.event== .disposedAtYearEnd))
     (annualAssessment175 x).2,baseLine (pending && x.event== .death) (annualAssessment175 x).1]

def districtCharge (n : Nat) : Conservation175 :=
  {work:=⟨true,some true,true,false,2400-n,0,10000⟩,totalAssessedDistrict:=7000,
   totalChargedTaxpayer:=n,assessmentPaid:=n}

theorem annual_assessment_examples :
    (ExpenseLaw.soilWork (annualLand175 (districtCharge 900))).1=1570 ∧
    (ExpenseLaw.soilWork (annualLand175 (districtCharge 550))).1=2400 ∧
    annualAssessment175 {districtCharge 900 with event:= .death,yearsAfterPayment:=4}=(420,0) ∧
    annualAssessment175 {districtCharge 900 with event:= .disposedBeforeYearEnd,yearsAfterPayment:=4}=(0,420) :=
  by decide

def lines180 (x : ExpenseLaw.ConditionLand) : List EstimateLine :=
  [baseLine x.facts.businessOfFarming (ExpenseLaw.tillage x),
   metTest x.facts.taxpayerOrTenantUsedInFarmingBeforeOrWhenIncurred,
   metTest (x.facts.elected && x.prescribedFilingByExtendedReturnDate && !x.revokedWithConsent)]

def lines195 (x : StartupFacts) : List EstimateLine :=
  let p := CompanyGroupLaw.startupPool false x
  let z := CompanyGroupLaw.poolForPeriod p
  let d := CompanyGroupLaw.startMonth x
  let last := x.finalMonthAtCompleteDisposal.getD 12
  let time := d.valid && d.year≥2005 && d.year≤x.year && last≥1 && last≤12 &&
    (d.year<x.year || d.month≤last)
  let elect := time && x.timelyWithExtensionsAndRetained
  let endEarly := elect && x.finalMonthAtCompleteDisposal.isSome && p.monthsAtYearEnd<180
  let t := metTest
  let bucket := fun k => baseLine time
    (((x.pool.filter (fun y => CompanyGroupLaw.canStart false y && y.purpose==k)).map (·.dollars)).sum)
  let year10 := elect && p.initialTaxYear2010StartUp
  [taxLine (!elect) "No current §195 deduction.",fractionLine elect z.yearlyNumerator 180,
   baseLine elect z.immediate,baseLine elect p.cost,baseLine elect (CompanyGroupLaw.firstExpense p),
   fractionLine elect (z.yearlyNumerator-180*z.immediate) 180,
   fractionLine endEarly (min z.remainingNumerator x.allowedUnderLossRule180ths) 180,
   t year10,baseLine year10 10000,baseLine year10 60000,
   t time,baseLine time p.cost,baseLine time p.cost,bucket .considerCreationOrAcquisition,
   bucket .createActiveBusiness,bucket .anticipationForProfitAndIncome,
   t (x.pool.any (·.currentlyDeductibleInSameBusiness)),
   t (x.pool.any (fun y => y.allowableTax || y.allowableInterest || y.allowableResearch || y.domestic174A)),
   quarterDate time d,quarterDate (time && x.acquiredActive.isSome) d,t elect,numbers elect 180]

end TaxLaw.IncomeDeductionsLaw

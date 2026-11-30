import TaxLaw.VestingAfterInterruptedWork

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

structure AccrualTests where
  accruedAnnual : Nat
  normalAnnualExcludingMedicalAndDisability : Nat
  earlyAnnualExcludingTemporaryBridges : Nat
  hypotheticalEarliestFullAnnual : Nat
  participationMonths : Nat
  hypotheticalMonthsAtNormal : Nat
  normalAnnualAtCurrentIncome : Nat
  accrualRatesForAllLaterYears : List Nat
  reachesNormalBenefitAtRetirement : Bool
  beforeSectionOldBenefit : Nat
  beforeSectionNewMethodBenefit : Nat
  creditedForOldPeriod : Nat
  firstTwoYearsServiceExempt : Bool
  exclusiveContracts412e3AndCashTest : Bool
  ageServiceReducesPriorProtectedBenefit : Bool
  unlawfulAgeRateReduction : Bool
  maintainsRequiredAccounts : Bool
  otherParticipantsAndMethodVerified : Bool
  similarlySituatedYoungerValue : Option Nat
  variableCreditIsMarketAndPrincipalProtected : Bool
  projectedInterestBP : Option Nat
  creditRatesEndingAtTermination : List Nat
  planTerminationTablesAndRateValid : Bool
  conversionDate : Option Date
  preConversionPlusApplicableSubsidy : Nat
  postConversionValue : Nat
  negativeIndexOtherThanVariableAnnuity : Bool
  deriving Repr, FromJson, ToJson

def worstLaterRate : List Nat → Bool
  | [] => true
  | r::rates => rates.all (fun y => 3*y ≤ 4*r) && worstLaterRate rates

def earlyFullPension (p : AccrualTests) :=
  Retirement.centsUp (min 400 p.participationMonths * p.hypotheticalEarliestFullAnnual) 400

def linearShareAccrual (p : AccrualTests) :=
  let n := p.hypotheticalMonthsAtNormal
  if n == 0 then none else some (Retirement.centsUp (min n p.participationMonths*p.normalAnnualAtCurrentIncome) n)

def noBackLoading (p : AccrualTests) :=
  p.reachesNormalBenefitAtRetirement && !p.accrualRatesForAllLaterYears.isEmpty && worstLaterRate p.accrualRatesForAllLaterYears

def priorAccrualFloor (p : AccrualTests) :=
  max p.beforeSectionOldBenefit ((p.beforeSectionNewMethodBenefit+1)/2)

def afterConversion (p : AccrualTests) :=
  p.conversionDate.any (fun d => d.stamp > 20050629)

def accrualPasses (v : IndividualPensionHistory) (a : AccrualTests) :=
  let method := a.firstTwoYearsServiceExempt || a.exclusiveContracts412e3AndCashTest ||
    a.accruedAnnual ≥ earlyFullPension a || noBackLoading a || (linearShareAccrual a).any (· ≤ a.accruedAnnual)
  let hybrid := !v.applicableDB411a13 || (a.variableCreditIsMarketAndPrincipalProtected &&
    a.projectedInterestBP.all (· ≤ 600) && a.planTerminationTablesAndRateValid)
  let converted := !afterConversion a || a.accruedAnnual ≥ a.preConversionPlusApplicableSubsidy+a.postConversionValue
  a.otherParticipantsAndMethodVerified && a.maintainsRequiredAccounts && !a.unlawfulAgeRateReduction &&
    (!v.definedBenefit || (!a.ageServiceReducesPriorProtectedBenefit && method && hybrid && converted &&
      a.creditedForOldPeriod ≥ priorAccrualFloor a))

structure RightsAmendment where
  changedSchedule : Bool
  oldVestingAtLaterOfAdoptionOrEffective : Nat
  canChooseOldScheduleTimely : Bool
  accruedReduced : Bool
  exception412d2Or4281 : Bool
  removesEarlyOrEarnedSubsidy : Bool
  eliminatesOptionalForm : Bool
  regulatoryBurdenReliefForEitherLoss : Bool
  onlyNondiscriminatoryESOPFormChange : Bool
  directDCTransferBothAuthorized : Bool
  informedVoluntaryTransferWithSingleSum : Bool
  sameTimingAndAtLeastSameAccountInSingleSum : Bool
  terminatedOrPartially : Bool
  permanentlyStopsWithout412 : Bool
  allAffectedFundedBenefitsOrAccountsVested : Bool
  prohibitedBenefitsForDesignatedEmployee : Bool
  patternOfAbuseOrDiscriminatoryForfeiture : Bool
  deriving Repr, ToJson, FromJson

def permittedFormChange (v : IndividualPensionHistory) (x : RightsAmendment) :=
  x.onlyNondiscriminatoryESOPFormChange || (!v.definedBenefit &&
    ((x.directDCTransferBothAuthorized && x.informedVoluntaryTransferWithSingleSum) ||
     x.sameTimingAndAtLeastSameAccountInSingleSum))

def amendmentPreservesBenefits (v : IndividualPensionHistory) (x : RightsAmendment) :=
  let protectedOld := !x.changedSchedule ||
    (v.statedVestedPercent ≥ x.oldVestingAtLaterOfAdoptionOrEffective &&
      (countedVestingYears v < 3 || x.canChooseOldScheduleTimely))
  let loss := !x.regulatoryBurdenReliefForEitherLoss && (x.removesEarlyOrEarnedSubsidy ||
    (x.eliminatesOptionalForm && !permittedFormChange v x))
  let terminated := x.terminatedOrPartially || x.permanentlyStopsWithout412
  protectedOld && (x.exception412d2Or4281 || (!x.accruedReduced && !loss)) &&
    (!terminated || x.allAffectedFundedBenefitsOrAccountsVested || x.prohibitedBenefitsForDesignatedEmployee)

structure OwnershipOfPension where
  vesting : IndividualPensionHistory
  accrual : AccrualTests
  amendment : RightsAmendment
  exempt : ExcludedBenefitPlan
  preERISATests : Bool
  employeeBalanceOrEquivalent : Option Nat
  employerContributionsNet : Nat
  employeeContributionsNet : Nat
  earlierPlanInterest : Nat
  annuallyCompoundedRequiredInterest : Nat
  deriving Repr, ToJson, FromJson

def personallyEarnedBenefit (x : OwnershipOfPension) : Option Nat :=
  let total := x.accrual.accruedAnnual
  let all := x.employerContributionsNet+x.employeeContributionsNet
  if x.employeeBalanceOrEquivalent.isSome then x.employeeBalanceOrEquivalent.filter (· ≤ total)
  else if x.vesting.definedBenefit || all == 0 then none
  else some (DRD.ratio x.employeeContributionsNet all total)

def employeeVestingPasses (x : OwnershipOfPension) : Option Bool := do
  if !ordinaryParticipationTest x.exempt then return x.preERISATests
  let v := x.vesting
  guard (v.clausesReinstatementAndOtherRestrictionsReviewed && x.accrual.otherParticipantsAndMethodVerified &&
    v.electedExcludedRolloverPresentValue ≤ v.fullPresentValue && (personallyEarnedBenefit x).isSome &&
    v.statedVestedPercent ≤ 100 && v.ageNowInMonths ≥ v.ageAtAdmissionInMonths)
  let individual := x.amendment.prohibitedBenefitsForDesignatedEmployee ||
    (v.statedVestedPercent ≥ protectedVesting v && (!consentNeededToClose v || v.consentToCashOut))
  return individual && accrualPasses v x.accrual && amendmentPreservesBenefits v x.amendment
end TaxLaw.CorporateEarningsLaw

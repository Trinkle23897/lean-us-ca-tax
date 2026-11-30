import TaxLaw.MarketEntries
import TaxLaw.PersonalPlanExcises
import TaxLaw.ProfitSharing
import TaxLaw.BenefitFund
import TaxLaw.SharedPlans

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure SponsorContributions where
  kind : RetirementForm
  payments : EmployeePlan.Contributions
  statutory404Maximum : Option Nat := none
  exemptEmployerOrGovernmentPlan : Bool := false
  currentReturnedWithin404a6 : Nat := 0
  before1987 : Nat := 0
  priorReturned : Nat := 0
  selfEmployedRequiredAndEarned : Option (Nat × Nat) := none
  excludedMatchingIfDBFirst : Nat := 0
  excludedNonbusinessSimpleOrSEP : Nat := 0
  employerOrFamily : Bool := false
  definedBenefitElection : Bool := false
  dbContributions : Nat := 0
  multiemployerFullFundingLimit : Option Nat := none
  deriving Repr, ToJson, FromJson

def qualifiedSponsor (x : SponsorContributions) :=
  !x.exemptEmployerOrGovernmentPlan && ([RetirementForm.trust401,.plan403a,.sep,.simplePlan].contains x.kind)
def combinedPlanExclusion (x : SponsorContributions) :=
  if x.definedBenefitElection then min x.dbContributions (x.multiemployerFullFundingLimit.getD x.dbContributions)
  else x.excludedMatchingIfDBFirst + (if x.employerOrFamily then 0 else x.excludedNonbusinessSimpleOrSEP)
def selfEmployedAllowance (x : SponsorContributions) :=
  ((x.selfEmployedRequiredAndEarned.map (fun p => p.1-p.2)).getD 0 : Nat)

def employerContributions4972 (x : SponsorContributions) : EmployeePlan.Budget :=
  let prior := x.payments.priorEmployerOverage-x.priorReturned
  let current := x.payments.currentEmployerContributions-x.currentReturnedWithin404a6-
    x.before1987-combinedPlanExclusion x
  let maximum := x.statutory404Maximum.getD (EmployeePlan.employerCap x.payments) +
    selfEmployedAllowance x
  let allowed := min maximum (prior+current)
  let unused := if qualifiedSponsor x then prior+current-allowed else 0
  ⟨maximum,allowed,min prior allowed,unused,(unused+5)/10⟩

def employerExcessRows (x : SponsorContributions) : TradeRows :=
  let q := qualifiedSponsor x
  let a := employerContributions4972 x
  let charge := a.unusedEmployerAmounts
  let prior := x.payments.priorEmployerOverage-x.priorReturned-a.usedPriorFor4972
  let used := a.allowed-a.usedPriorFor4972
  let amt (v : Nat) := valueIf q v
  let eligible (k : RetirementForm) := valueIf (q && x.kind == k) charge
  let self := q && x.selfEmployedRequiredAndEarned.isSome
  let p := x.selfEmployedRequiredAndEarned.getD (0,0)
  let db := x.definedBenefitElection

  [[ratioIf q charge 10],
   [ratioIf q charge 10],
   [amt charge],
   [amt charge],
   [amt (charge-prior)],
   [amt x.payments.currentEmployerContributions],
   [amt used],
   [amt prior],
   [amt x.priorReturned],
   [amt a.usedPriorFor4972],
   [amt a.allowed],
   [amt a.usedPriorFor4972],
   [amt used],
   [amt x.currentReturnedWithin404a6],
   [valueIf self (selfEmployedAllowance x)],
   [valueIf self p.1],
   [valueIf self p.2],
   [valueIf self (selfEmployedAllowance x)],
   [amt x.before1987],
   [valueIf (q && !db) (combinedPlanExclusion x)],
   [valueIf (q && !db) x.excludedMatchingIfDBFirst],
   [valueIf (q && !db && !x.employerOrFamily) x.excludedNonbusinessSimpleOrSEP],
   [checkIf (q && !db) "Apply combined limits to defined benefit contributions first"],
   [valueIf (q && db) (combinedPlanExclusion x), checkIf (q && db) "Apply combined limits to defined contribution plans first"],
   [amt charge],
   [amt charge],
   [eligible .trust401],
   [eligible .plan403a],
   [eligible .sep],
   [eligible .simplePlan],
   [valueIf x.exemptEmployerOrGovernmentPlan 0],
   [traceIf self "401(c)(4) employer"]]


def welfareDisqualificationRows (x : EmployeePlan.Fund) : TradeRows :=
  let levy := EmployeePlan.employerTax x
  let post (t : Bool) := ratioIf (t && !x.fromExistingReserve512) x.postretireeMedicalOrLifeCents 100

  [[ratioIf (x.employerCount > 0) levy 100],
   [ratioIf (x.employerCount > 0) levy 100]] ++
  List.replicate 4 [ratioIf (x.employerCount > 0 && levy > 0) levy 100] ++
  [[post x.keyAccountRequiredNotUsed],
   [post (x.discriminatory505b && !x.collectiveGoodFaithFinding)],
   [ratioIf true (x.employerReversionCents-x.neverAllowedForReversionCents : Nat) 100],
   [traceIf x.collectiveGoodFaithFinding "Discrimination ground inapplicable"],
   [ratioIf true x.neverAllowedForReversionCents 100],
   [ratioIf x.fromExistingReserve512 x.postretireeMedicalOrLifeCents 100],
   [checkIf true "Apply section 419 and 419A definitions"]]


structure DiscountElection where
  domesticOrRegulationsExtend : Bool
  electedUnrevoked : Bool
  for132h : Bool
  continuousDiscountRights : Bool
  lineExisted1984 : Bool
  groupCompensation : Nat
  groupBenefits132a1or2 : Nat
  deriving Repr, ToJson, FromJson

def chargeFringes (x : DiscountElection) :=
  EmployeePlan.fringe (x.domesticOrRegulationsExtend && x.electedUnrevoked) x.for132h
    x.continuousDiscountRights x.lineExisted1984 x.groupCompensation x.groupBenefits132a1or2

def electedFringesRows (x : DiscountElection) : TradeRows :=
  let elected := x.domesticOrRegulationsExtend && x.electedUnrevoked
  let a := chargeFringes x

  [[ratioIf elected a.2 100],
   [ratioIf elected (100*x.groupBenefits132a1or2-x.groupCompensation : Nat) 100],
   [valueIf elected x.groupBenefits132a1or2],
   [ratioIf elected x.groupCompensation 100],
   [valueIf elected x.groupCompensation],
   [valueIf elected x.groupCompensation]] ++
  List.replicate 4 [traceIf a.1 "Treat preexisting lines together for specified discounts and services"] ++
  [[traceIf x.electedUnrevoked "Continuing election"],
   [valueIf elected x.groupCompensation],
   [valueIf (!x.domesticOrRegulationsExtend) 0]]


structure ReturnOfExcess where
  kind : RetirementForm
  amounts : EmployeePlan.Testing
  forfeiture : Bool
  deriving Repr, ToJson, FromJson

def testedPlan (x : ReturnOfExcess) :=
  [RetirementForm.trust401,.plan403a,.annuity403b,.sep,.plan501c18,.previouslyDetermined].contains x.kind
def planExcessTax (x : ReturnOfExcess) : Option Nat :=
  if testedPlan x then (EmployeePlan.assessment x.amounts).toOption.map EmployeePlan.Failure.federalEmployerChargeCents
  else some 0

def testFailureRows (x : ReturnOfExcess) : TradeRows :=
  let y := x.amounts
  let f := EmployeePlan.failures y
  let q := testedPlan x && (planExcessTax x).isSome
  let charge := ratioIf q f.federalEmployerChargeCents 100
  let eligible (k : RetirementForm) := traceIf (x.kind == k) "Covered plan"

  [[charge, checkIf (testedPlan x && !q) "Verify plan-year deadline and earnings"],
   [valueIf q y.excess],
   [valueIf q y.excessAggregate],
   [charge],
   [valueIf q y.excess],
   [valueIf q y.excessAggregate],
   [traceIf q "Plan subject to testing"],
   [eligible .trust401],
   [eligible .plan403a],
   [eligible .annuity403b],
   [eligible .sep],
   [eligible .plan501c18],
   [eligible .previouslyDetermined],
   [dateIf q f.ordinaryDeadline, valueIf q f.excessRemedied],
   [countIf (q && !x.forfeiture && f.excessRemedied > 0) y.day.year]]


structure EmployeePlanDues where
  deductions : SponsorContributions
  welfare : EmployeePlan.Fund
  discounts : DiscountElection
  testing : ReturnOfExcess
  deriving Repr, ToJson, FromJson

def totalPlanDues (x : EmployeePlanDues) : Option Nat := do
  guard (x.welfare.employerCount > 0 && x.welfare.verifiedEarningsNetUndeductedReturnRemovedAndItemsDisjoint &&
    x.welfare.neverAllowedForReversionCents ≤ x.welfare.employerReversionCents)
  let test ← planExcessTax x.testing
  return (employerContributions4972 x.deductions).unusedEmployerAmounts*10 +
    EmployeePlan.employerTax x.welfare + (chargeFringes x.discounts).2 + test

def priorFirst : SponsorContributions :=
  {kind := .trust401, payments := ⟨[100000],5000,26000⟩, priorReturned := 2000}
def groupDiscounts : DiscountElection := ⟨true,true,false,true,true,50000,600⟩
def laterExcessReturn : ReturnOfExcess := ⟨.trust401,EmployeePlan.adp true,false⟩
def fourEmployerTaxes : EmployeePlanDues :=
  ⟨priorFirst,EmployeePlan.funded true false,groupDiscounts,laterExcessReturn⟩

theorem employer_uses_returns_and_prior_first :
    (employerContributions4972 priorFirst).usedPriorFor4972 = 24000 ∧
    (employerContributions4972 priorFirst).unusedEmployerAmounts = 4000 ∧
    totalPlanDues fourEmployerTaxes = some 1353000 := by decide +kernel
theorem election_excludes_other_relief :
    combinedPlanExclusion {priorFirst with excludedMatchingIfDBFirst := 5000, definedBenefitElection := true, dbContributions := 2000} = 2000 := by decide +kernel

def employerPlanTaxesCalcRule (k : String) (x : EmployeePlanDues) : Option (Resolution Nat) := do
  guard (["US:4972","US:4976","US:4977","US:4979"].contains k)
  let r ← totalPlanDues x
  return .onlyWhen true r r

theorem employerPlanTaxesCalc_exact (k : String) (x : EmployeePlanDues) (r : Nat) :
    resolve (employerPlanTaxesCalcRule k) x = some r ↔ permits (employerPlanTaxesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive BusinessPlanIssue where
  | employerExcess (facts : SponsorContributions)
  | welfareDisqualification (facts : EmployeePlan.Fund)
  | electedFringes (facts : DiscountElection)
  | testFailure (facts : ReturnOfExcess)
  deriving Repr, ToJson, FromJson

def employerPlanTaxesPlan : BusinessPlanIssue → Plan TradeEffect
  | .employerExcess x => ⟨"US:4972",employerExcessRows x⟩
  | .welfareDisqualification x => ⟨"US:4976",welfareDisqualificationRows x⟩
  | .electedFringes x => ⟨"US:4977",electedFringesRows x⟩
  | .testFailure x => ⟨"US:4979",testFailureRows x⟩

abbrev employerPlanTaxesRule := readPlan employerPlanTaxesPlan
theorem employerPlanTaxes_cases (k : String) (x : BusinessPlanIssue) (v : Judgments TradeEffect) :
    resolve (employerPlanTaxesRule k) x = some v ↔ permits (employerPlanTaxesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw

import TaxLaw.MarketEntries
import TaxLaw.HealthPlanAndReimbursement
import TaxLaw.MaternityBenefits
import TaxLaw.EnrollmentRules

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for HealthPlans.Denial
inductive CreditablePlan where
  | group | individual | medicare | medicaid | military | indian | stateRisk | federal | publicPlan | peaceCorps | excepted | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive HealthCondition where
  | status | diagnosis | claims | treatment | history | genetic | insurability | disability | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive HealthAction where
  | eligibility | higherPremium | groupRate | testRequest | requireTest | resultsForPayment | acquireInformation | clinician | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure PlanEntry where
  policy : BenefitTaxPolicy
  request : HealthPlans.Request
  year : Nat := 2025
  creditable : CreditablePlan := .group
  priorCoverageDays : Nat := 0
  longestGapExcludingWaiting : Nat := 0
  legacyTradeAdjustment : Bool := false
  electedCoveredCategory : Bool := false
  matchingCategory : Bool := true
  waitingDays : Nat := 0
  affiliationDays : Nat := 0
  medicalAdviceInPreviousSixMonths : Bool := false
  priorConditionLimit : Bool := false
  late : Bool := false
  pregnancy : Bool := false
  coveredNewbornDayThirty : Bool := false
  coveredAdoptedMinorDayThirty : Bool := false
  absentDiagnosisGeneticOnly : Bool := false
  coverageEnded : Option California.Date := none
  statePremiumAssistance : Bool := false
  stateDisclosureRequested : Bool := false
  deriving Repr, ToJson, FromJson

structure EnrollmentRight where
  statutoryThrough : California.Date
  protectedThrough : California.Date
  mustEnroll : Bool
  effectiveBy : Option California.Date
  retainedPriorDays : Nat
  permittedExclusionDays : Nat
  stateNotice : Bool
  deriving Repr, DecidableEq, ToJson

-- §9801(f)(2) counts the event day. 26 CFR 54.9801-6(b)(3) requires
-- at least 30 days after the triggering date or later availability.
def enrollAccess (x : PlanEntry) : EnrollmentRight :=
  let r := x.request
  let joining := HealthPlans.joining r.reason
  let start := if joining && r.dependentCoverageAvailableFrom.stamp > r.eventDate.stamp
    then r.dependentCoverageAvailableFrom else r.eventDate
  let statutory := HealthPlans.protectedThrough r
  let cutoff := if joining then California.Statute.plusDays 30 start else statutory
  let applies := HealthPlans.applies 9801 (operativeScope x.policy)
  let enroll := applies && (HealthPlans.mustAccept r ||
    (joining && r.eligibleForRequest && start.stamp ≤ r.requestedOn.stamp && r.requestedOn.stamp ≤ cutoff.stamp))
  let effective := if !enroll || r.reason == .medicaidOrChipLossOrAssistance then none else
    if r.reason == .adoptionOrPlacement || r.reason == .birth then some start else
      some (Procedure.months {r.requestedOn with day := 1} 1)
  let continuity := x.longestGapExcludingWaiting < 63
  let credit := x.creditable != .none && x.creditable != .excepted && continuity &&
    (!x.electedCoveredCategory || x.matchingCategory)
  let days := if credit then x.priorCoverageDays else 0
  let protectedChild := continuity && (x.coveredNewbornDayThirty || x.coveredAdoptedMinorDayThirty)
  let limit := if applies && x.year < 2014 && x.priorConditionLimit &&
    x.medicalAdviceInPreviousSixMonths && !x.absentDiagnosisGeneticOnly && !x.pregnancy && !protectedChild then
      let after := Procedure.months start (if x.late && !enroll then 18 else 12)
      Home.ordinal after - Home.ordinal start - days else 0
  ⟨statutory,cutoff,enroll,effective,days,limit,applies && x.statePremiumAssistance⟩

structure IndividualEligibility where
  policy : BenefitTaxPolicy
  action : HealthAction
  cause : HealthCondition
  adverseDistinction : Bool := true
  authorizedWellness : Bool := false
  manifestedConditionOnly : Bool := false
  researchVoluntaryAndApproved : Bool := false
  paymentMinimum : Bool := false
  prenatal : Bool := false
  assisted : Bool := false
  underwriting : Bool := false
  incidental : Bool := false
  beforeEnrollment : Bool := false
  continuousChurchProvision : Bool := false
  employeeOfSmallOrSelfEmployed : Bool := false
  afterInitialNinety : Bool := false
  deriving Repr, ToJson, FromJson

def legacyChurchRule (x : IndividualEligibility) :=
  x.continuousChurchProvision && (x.employeeOfSmallOrSelfEmployed || x.afterInitialNinety) &&
    x.cause == .insurability && x.action == .eligibility
def eligibilitySubject (x : IndividualEligibility) :=
  let s := operativeScope x.policy
  HealthPlans.applies 9802 (if x.cause == .genetic then {s with participatingEmployeesFirstDay := 2} else s)
def eligibilityBar (x : IndividualEligibility) : Bool :=
  if !eligibilitySubject x || legacyChurchRule x then false else
  let genetic := x.cause == .genetic
  let distinction := x.adverseDistinction && x.cause != .none
  match x.action with
  | .eligibility => distinction
  | .higherPremium => distinction && !x.authorizedWellness
  | .groupRate => genetic && !x.manifestedConditionOnly
  | .testRequest => genetic && !(x.researchVoluntaryAndApproved && !x.underwriting)
  | .requireTest => genetic
  | .resultsForPayment => genetic && !x.paymentMinimum
  | .acquireInformation => genetic && (x.underwriting || (x.beforeEnrollment && !x.incidental))
  | .clinician | .none => false
structure EmployerRenewal where
  policy : BenefitTaxPolicy
  facts : HealthPlans.Denial
  deriving Repr, ToJson, FromJson

structure DependentLeave where
  policy : BenefitTaxPolicy
  first : California.Date
  otherwiseEnds : California.Date
  serious : Bool
  medicallyNecessary : Bool
  losesStatus : Bool
  dependent : Bool
  enrolledByStudentStatus : Bool
  certified : Bool
  changed : Bool
  dependentCoverageContinues : Bool
  deriving Repr, ToJson, FromJson

def studentProtection (x : DependentLeave) : Option California.Date := do
  guard (HealthPlans.applies 9813 (operativeScope x.policy) && x.serious && x.medicallyNecessary && x.losesStatus &&
    x.dependent && x.enrolledByStudentStatus && x.certified && x.first.valid && x.otherwiseEnds.valid &&
    x.first.stamp ≤ x.otherwiseEnds.stamp)
  return HealthPlans.earlierOf (Procedure.months x.first 12) x.otherwiseEnds

inductive GroupEnrollmentResult where
  | enrollment (v : EnrollmentRight)
  | conduct (applies prohibited : Bool)
  | renewal (required : Bool)
  | maternity (v : Option HealthPlans.StayResult)
  | leave (untilDate : Option California.Date) (continuesAfterChange : Bool)
  deriving Repr, DecidableEq, ToJson

def newbornEnrollment : PlanEntry :=
  {policy := planTermsExample, request := ⟨.birth,true,false,false,false,
    ⟨2025,6,1⟩,⟨2025,1,1⟩,⟨2025,7,1⟩⟩}
def oneEmployeeRule : IndividualEligibility :=
  {policy := {planTermsExample with scope := HealthPlans.ordinary 1}, action := .eligibility, cause := .genetic}
theorem later_enrollment_protected :
    (enrollAccess newbornEnrollment).statutoryThrough = ⟨2025,6,30⟩ ∧
    (enrollAccess newbornEnrollment).effectiveBy = some ⟨2025,6,1⟩ ∧
    (eligibilityBar oneEmployeeRule) := by decide +kernel

def planEntryPeriodsValue (x : PlanEntry) : GroupEnrollmentResult :=
  .enrollment (enrollAccess x)

def entryDecisionsValue (x : IndividualEligibility) : GroupEnrollmentResult :=
  .conduct (eligibilitySubject x) (eligibilityBar x)

def groupRenewalValue (x : EmployerRenewal) : GroupEnrollmentResult :=
  .renewal (HealthPlans.applies 9803 (operativeScope x.policy) &&
    x.facts.multiemployerOrWelfareArrangement && !HealthPlans.exception9803 x.facts)

def deliveryProtectionValue (x : HealthPlans.StayTax) : GroupEnrollmentResult :=
  .maternity (HealthPlans.stayTax x).toOption

def leaveContinuityValue (x : DependentLeave) : GroupEnrollmentResult :=
  let d := studentProtection x
  .leave d (d.isSome && x.changed && x.dependentCoverageContinues)


def planEntryPeriodsRows (x : PlanEntry) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := enrollAccess x
  let r := x.request
  let e := r.reason
  let block := decide (x.longestGapExcludingWaiting ≥ 63)
  let old := decide (x.year < 2014)
  let join := HealthPlans.joining e
  let chip := e == .medicaidOrChipLossOrAssistance
  let loss := !join && !chip

  List.flatten
    [[[countIf x.priorConditionLimit a.permittedExclusionDays],
      [ok (old && x.medicalAdviceInPreviousSixMonths)],
      [countIf old (if x.late && !a.mustEnroll then 18 else 12)],
      [countIf old a.retainedPriorDays],
      [ok x.priorConditionLimit],
      [ok x.priorConditionLimit],
      [ok x.absentDiagnosisGeneticOnly],
      [day a.effectiveBy],
      [ok (x.late && !a.mustEnroll)],
      [ok (!x.late)],
      [ok a.mustEnroll],
      [countIf true x.waitingDays],
      [countIf old a.retainedPriorDays],
      [ok (x.creditable == .group)],
      [ok (x.creditable == .individual)],
      [ok (x.creditable == .medicare)],
      [ok (x.creditable == .medicaid)],
      [ok (x.creditable == .military)],
      [ok (x.creditable == .indian)],
      [ok (x.creditable == .stateRisk)],
      [ok (x.creditable == .federal)],
      [ok (x.creditable == .publicPlan)],
      [ok (x.creditable == .peaceCorps)],
      [ok (x.creditable == .excepted)],
      [ok block],
      [ok block],
      [countIf old x.affiliationDays],
      [countIf old x.affiliationDays],
      [countIf old (max x.affiliationDays x.waitingDays)]],
     List.replicate 3 [ok (old && x.legacyTradeAdjustment)],
     [[ok (old && !x.electedCoveredCategory)],
      [ok (old && x.electedCoveredCategory && x.matchingCategory)]],
     List.replicate 3 [traceIf (old && x.electedCoveredCategory) "Disclose election and effect"],
     [[countIf old a.retainedPriorDays],
      [ok (x.coveredNewbornDayThirty && !block)],
      [ok (x.coveredAdoptedMinorDayThirty && !block)],
      [ok x.pregnancy],
      [ok block]],
     List.replicate 3 [day (if old then x.coverageEnded else none)],
     [[day (if old then x.coverageEnded.map (fun d => Procedure.months d 24) else none)],
      [day (if old then x.coverageEnded else none)],
      [day (if old then x.coverageEnded else none)],
      [countIf old x.priorCoverageDays],
      [countIf old x.waitingDays],
      [day (if old then x.coverageEnded else none)]],
     List.replicate 4 [checkIf (old && x.electedCoveredCategory) "Coverage disclosure, reasonable cost and implementing rules"],
     [[ok (loss && a.mustEnroll)],
      [ok (loss && r.otherCoverageAtOffer)],
      [ok (loss && (!r.statementProperlyRequiredWithNotice || r.providedStatement))],
      [ok loss],
      [ok (e == .cobraExhausted)],
      [ok (e == .otherEligibilityLost || e == .contributionStopped)],
      [dateIf loss a.protectedThrough]],
     List.replicate 5 [ok (join && a.mustEnroll)],
     [[dateIf join a.statutoryThrough, dateIf join a.protectedThrough],
      [dateIf join r.dependentCoverageAvailableFrom],
      [dateIf join r.eventDate],
      [day (if join then a.effectiveBy else none)],
      [day (if e == .marriage then a.effectiveBy else none)],
      [day (if e == .birth then a.effectiveBy else none)],
      [day (if e == .adoptionOrPlacement then a.effectiveBy else none)]],
     List.replicate 3 [dateIf chip a.protectedThrough],
     [[traceIf a.stateNotice "State assistance notice"],
      [traceIf a.stateNotice "State assistance notice"],
      [ok x.stateDisclosureRequested]]]

def entryDecisionsRows (x : IndividualEligibility) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let a := eligibilitySubject x
  let b := eligibilityBar x
  let c := x.cause
  let k := x.action
  let g := c == .genetic

  List.flatten
    [[[ok (b && k == .eligibility)],
      [ok (a && c == .status)],
      [ok (a && c == .diagnosis)],
      [ok (a && c == .claims)],
      [ok (a && c == .treatment)],
      [ok (a && c == .history)],
      [ok (a && c == .genetic)],
      [ok (a && c == .insurability)],
      [ok (a && c == .disability)]],
     List.replicate 3 [traceIf a "Uniform benefit restrictions subject to §9801"],
     [[ok (b && k == .eligibility)],
      [ok (b && k == .higherPremium)],
      [ok (a && k == .groupRate && !b)],
      [ok (a && k == .groupRate && !b)],
      [ok (a && x.authorizedWellness)],
      [ok (b && k == .groupRate)],
      [ok (a && k == .groupRate && x.manifestedConditionOnly)],
      [ok (b && (k == .testRequest || k == .requireTest))],
      [ok (k == .clinician)],
      [ok (a && k == .resultsForPayment && x.paymentMinimum)],
      [ok (a && k == .resultsForPayment && x.paymentMinimum)]],
     List.replicate 8 [ok (g && k == .testRequest && x.researchVoluntaryAndApproved && !x.underwriting)],
     [[ok (b && k == .acquireInformation && x.underwriting)],
      [ok (b && k == .acquireInformation && x.beforeEnrollment)],
      [ok (g && x.incidental && !x.underwriting)],
      [ok (g && a)],
      [ok (legacyChurchRule x)],
      [ok (legacyChurchRule x && x.employeeOfSmallOrSelfEmployed)],
      [ok (legacyChurchRule x && x.afterInitialNinety)],
      [ok x.continuousChurchProvision],
      [ok g],
      [ok (g && x.prenatal)],
      [ok (g && x.assisted)]]]

def groupRenewalRows (x : EmployerRenewal) : TradeRows :=
  let v := groupRenewalValue x
  let ok (b : Bool) := traceIf b "Applicable"
  let s := x.facts

  [[ok (v == .renewal true)],
   [ok s.unpaid],
   [ok s.intentionalFraud],
   [ok s.materialNoncompliance],
   [ok s.exitingRegion],
   [ok (s.networkNoEnrolleesLivingResidingOrWorkingInArea && s.ruleAppliedUniformly)],
   [ok s.failureOfAgreementOrCoveredEmployment],
   [ok s.multiemployerOrWelfareArrangement]]

def deliveryProtectionRows (x : HealthPlans.StayTax) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let s := x.stay
  let a := HealthPlans.federalStay s
  let early := s.dischargeDeterminedByProperProviderConsultingMother
  let charge := ((HealthPlans.stayTax x).toOption.map (·.section4980DOnThisFailureCents)).getD 0

  List.flatten
    [[[pay (HealthPlans.failure s) charge],
      [ok (a && !early)],
      [countIf (a && !s.caesarean && !early) 48],
      [countIf (a && s.caesarean && !early) 96],
      [ok (a && s.requiresPriorAuthorizationForProtectedStay)],
      [ok early]],
     List.replicate 5 [ok (a && s.prohibitedIncentiveOrReimbursementOrEligibilityPractice)],
     [[ok (a && !s.sameOrBetterForEveryLaterPortion)]],
     List.replicate 3 [traceIf a "Mother retains choice"],
     [[ok (!s.coveredMaternityStay)],
      [ok (a && s.sameOrBetterForEveryLaterPortion)],
      [ok (a && !s.prohibitedIncentiveOrReimbursementOrEligibilityPractice)]],
     List.replicate 4 [ok (s.rule != .federalOnly)]]

def leaveContinuityRows (x : DependentLeave) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := (studentProtection x).isSome

  List.flatten
    [[[ok (x.serious && x.medicallyNecessary && x.losesStatus)],
      [ok x.serious],
      [ok x.medicallyNecessary],
      [ok x.losesStatus],
      [day (studentProtection x)],
      [dateIf a (Procedure.months x.first 12)],
      [dateIf a x.otherwiseEnds],
      [ok x.dependent],
      [ok x.dependent],
      [ok x.enrolledByStudentStatus],
      [ok x.certified],
      [traceIf x.enrolledByStudentStatus "Include protection with status certification request"],
      [day (studentProtection x)]],
     List.replicate 5 [day (if x.changed && x.dependentCoverageContinues then studentProtection x else none)]]

inductive EnrollRightsQuestion where
  | planEntryPeriods (facts : PlanEntry)
  | entryDecisions (facts : IndividualEligibility)
  | groupRenewal (facts : EmployerRenewal)
  | deliveryProtection (facts : HealthPlans.StayTax)
  | leaveContinuity (facts : DependentLeave)
  deriving Repr, ToJson, FromJson

def enrollRightsPlan : EnrollRightsQuestion → Plan TradeEffect
  | .planEntryPeriods x => ⟨"US:9801",planEntryPeriodsRows x⟩
  | .entryDecisions x => ⟨"US:9802",entryDecisionsRows x⟩
  | .groupRenewal x => ⟨"US:9803",groupRenewalRows x⟩
  | .deliveryProtection x => ⟨"US:9811",deliveryProtectionRows x⟩
  | .leaveContinuity x => ⟨"US:9813",leaveContinuityRows x⟩

abbrev enrollRightsRule := readPlan enrollRightsPlan
theorem enrollRights_cases (k : String) (x : EnrollRightsQuestion) (v : Judgments TradeEffect) :
    resolve (enrollRightsRule k) x = some v ↔ permits (enrollRightsRule k) x v :=
  prescribed_effect _ _ _

def enrollRightsAnswer (x : EnrollRightsQuestion) :=
  some (match x with
    | .planEntryPeriods q => planEntryPeriodsValue q
    | .entryDecisions q => entryDecisionsValue q
    | .groupRenewal q => groupRenewalValue q
    | .deliveryProtection q => deliveryProtectionValue q
    | .leaveContinuity q => leaveContinuityValue q)

def enrollRightsCalcRule (k : String) (x : EnrollRightsQuestion) : Option (Resolution GroupEnrollmentResult) := do
  let ok : Bool := match x with
    | .planEntryPeriods _ => k == "US:9801"
    | .entryDecisions _ => k == "US:9802"
    | .groupRenewal _ => k == "US:9803"
    | .deliveryProtection _ => k == "US:9811"
    | .leaveContinuity _ => k == "US:9813"
  guard ok
  let r ← enrollRightsAnswer x
  return .onlyWhen true r r

theorem enrollRightsCalc_exact (k : String) (x : EnrollRightsQuestion) (r : GroupEnrollmentResult) :
    resolve (enrollRightsCalcRule k) x = some r ↔ permits (enrollRightsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw

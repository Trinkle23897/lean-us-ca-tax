import TaxLaw.GroupBenefits
namespace TaxLaw.HealthPlans
open SourceReading Procedure Merchants Lean
inductive CoverageRule where
  | federalOnly | californiaHSC1367_62 | otherQualifyingStateLaw
  deriving Repr,DecidableEq,ToJson,FromJson
/-- Coverage limits, not advice on individual treatment. -/
structure Stay where
  rule : CoverageRule
  scope : Scope
  coveredMaternityStay : Bool
  caesarean : Bool
  restrictedAtHours : Nat
  dischargeDeterminedByProperProviderConsultingMother : Bool
  caContractCoversQualifyingFollowupWhenPrescribedWithin48Hours : Bool
  requiresPriorAuthorizationForProtectedStay : Bool
  prohibitedIncentiveOrReimbursementOrEligibilityPractice : Bool
  sameOrBetterForEveryLaterPortion : Bool
  caSecondDayNoWorse : Bool
  deriving Repr,ToJson,FromJson
def minimumHours (s : Stay) := if s.caesarean then 96 else 48
def limited (s : Stay) : Bool := s.restrictedAtHours < minimumHours s
def federalStay (s : Stay) := applies 9811 s.scope && s.coveredMaternityStay && s.rule==.federalOnly
def commonBreach (s : Stay) :=
 s.requiresPriorAuthorizationForProtectedStay || s.prohibitedIncentiveOrReimbursementOrEligibilityPractice
def violates9811 (s : Stay) :=
 (limited s && !s.dischargeDeterminedByProperProviderConsultingMother) ||
   commonBreach s || !s.sameOrBetterForEveryLaterPortion
def caEarly (s : Stay) := s.dischargeDeterminedByProperProviderConsultingMother &&
     s.caContractCoversQualifyingFollowupWhenPrescribedWithin48Hours
def violatesCa (s : Stay) :=
 (limited s && !caEarly s) || commonBreach s || !s.caSecondDayNoWorse
def failure (s : Stay) := federalStay s && violates9811 s
theorem ca_displaces (s : Stay) (h : s.rule = .californiaHSC1367_62) : failure s=false := by
 simp [failure,federalStay,h]
theorem consultation_alone (s : Stay) (early : limited s)
  (no : s.caContractCoversQualifyingFollowupWhenPrescribedWithin48Hours=false) : violatesCa s := by
 simp [violatesCa,caEarly,early,no]
theorem prior_auth_separate (s : Stay) (f : federalStay s)
  (q : s.requiresPriorAuthorizationForProtectedStay) : failure s := by
 simp [failure,f,violates9811,commonBreach,q]
def stayProtection : Article "US:9811" :=
  ⟨direct federalStay violates9811⟩
structure StayTax where
  stay : Stay
  consequencesIfFederalFailure : EmployeePlan.Defaults
  onlyOnePossibleFailureQualificationsAndStateAuthoritySettled2025 : Bool
  deriving Repr, ToJson, FromJson
structure StayResult where
  comparisonHours : Nat
  federalApplies : Bool
  federalFailure : Bool
  possibleCaContractFailure : Option Bool
  section4980DOnThisFailureCents : Nat
  deriving Repr,DecidableEq,ToJson
def stayTax (x : StayTax) : Except String StayResult := do
  let s := x.stay
  if !x.onlyOnePossibleFailureQualificationsAndStateAuthoritySettled2025 ||
      (s.rule==.californiaHSC1367_62 && !s.coveredMaternityStay) then
    throw "Confirm insurance contract type, scope, applicable state law and only one federal failure in 2025."
  let fc := failure s
  let ca := if s.rule==.californiaHSC1367_62 then some (violatesCa s) else none
  let d := x.consequencesIfFederalFailure
  let .chapter100 _ _ _ _ true := d.rule | throw "Only section 9811 is at issue here."
  if fc && (d.noncompliantDays==0 || d.liableWorkers==0) then
     throw "Confirm how many individuals and days this failure affected."
  let e ← EmployeePlan.form8928 d
  return ⟨minimumHours s,federalStay s,fc,ca,if fc then e.remainingCents else 0⟩
def consult (rule : CoverageRule) (consultation coversFollowup : Bool) : StayTax :=
 let s := Stay.mk rule (ordinary 10) true false 36 consultation coversFollowup false false true true
 let d : EmployeePlan.Defaults := ⟨.chapter100 10 10 true true true,1,3,0,false,false,false,
       false,false,50000,0,true⟩
 ⟨s,d,true⟩
end TaxLaw.HealthPlans

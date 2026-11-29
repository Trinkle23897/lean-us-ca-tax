import TaxLaw.RestrictedPlanProperty
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- Supply the first day of the window, and verify its anniversary
    against the termination date. Month ends lacking an anniversary
    require separate resolution. -/
structure UnderfundedTermination where
  sixMonthsBefore : Date
  terminated : Date
  insufficientForERISABenefitLiabilities : Bool
  deriving Repr, ToJson, FromJson

def windowEnd (t : UnderfundedTermination) := ISO.afterMonths t.sixMonthsBefore 12
def verifiedWindow (t : UnderfundedTermination) :=
  t.sixMonthsBefore.valid && t.terminated.valid && (windowEnd t).valid &&
  ISO.afterMonths t.sixMonthsBefore 6 == t.terminated

structure RestrictedPeriod where
  day : Date
  singleEmployerDefinedBenefit : Bool
  atRisk430i : Bool
  sponsorDebtorTitle11OrSimilar : Bool
  termination : Option UnderfundedTermination
  deriving Repr, ToJson, FromJson

def duringTermination (d : Date) (t : UnderfundedTermination) :=
  t.insufficientForERISABenefitLiabilities && t.sixMonthsBefore.stamp ≤ d.stamp && d.stamp < (windowEnd t).stamp

def restrictedPeriod (x : RestrictedPeriod) :=
  if x.day.valid && x.termination.all verifiedWindow then
    some (x.singleEmployerDefinedBenefit &&
      (x.atRisk430i || x.sponsorDebtorTitle11OrSimilar || x.termination.any (duringTermination x.day)))
  else none

theorem at_risk_or_termination (x : RestrictedPeriod) (v : Bool) :
    restrictedPeriod x = some v ↔
    x.day.valid ∧ x.termination.all verifiedWindow ∧ (v = true ↔ x.singleEmployerDefinedBenefit ∧
     (x.atRisk430i ∨ x.sponsorDebtorTitle11OrSimilar ∨ ∃ t, x.termination = some t ∧
      t.insufficientForERISABenefitLiabilities ∧ t.sixMonthsBefore.stamp ≤ x.day.stamp ∧
      x.day.stamp < (windowEnd t).stamp)) := by
  cases k : x.termination <;> cases v <;> simp [restrictedPeriod,duringTermination,k] <;> grind

structure Executive where
  sponsorOrGroupMember : Bool
  formerEmployee : Bool
  coveredFactsTestedAtTermination : Bool
  asDescribed162m3 : Bool
  underExchangeAct16a : Bool
  deriving Repr, ToJson, FromJson

def coveredAtTime (x : Executive) :=
  x.sponsorOrGroupMember && (x.asDescribed162m3 || x.underExchangeAct16a)

structure Protection where
  employee : Executive
  status : RestrictedPeriod
  deferredPlanOfSponsorOrGroupMember : Bool
  assetsReservedOrTransferredForEmployee : Bool
  setAsideBeforeRestrictedPeriod : Bool
  termsRestrictOrAssetsRestrictedForEmployeeInConnectionWithPeriodOrSimilarMeasure : Bool
  exemptByRegulation : Bool
  deriving Repr, ToJson, FromJson

def affectedAssets (x : Protection) (during : Bool) :=
  !x.exemptByRegulation && x.deferredPlanOfSponsorOrGroupMember && coveredAtTime x.employee &&
  x.status.singleEmployerDefinedBenefit &&
    (x.termsRestrictOrAssetsRestrictedForEmployeeInConnectionWithPeriodOrSimilarMeasure ||
      (during && x.assetsReservedOrTransferredForEmployee && !x.setAsideBeforeRestrictedPeriod))

def protectedAssets (x : Protection) : Option Bool :=
  if x.employee.formerEmployee != x.employee.coveredFactsTestedAtTermination then none
  else (restrictedPeriod x.status).map (affectedAssets x)

def TreatedAsProperty (x : Protection) :=
   x.status.singleEmployerDefinedBenefit ∧ ¬x.exemptByRegulation ∧ x.deferredPlanOfSponsorOrGroupMember ∧
   x.employee.sponsorOrGroupMember ∧ (x.employee.asDescribed162m3 ∨ x.employee.underExchangeAct16a) ∧
   ((restrictedPeriod x.status = some true ∧ x.assetsReservedOrTransferredForEmployee ∧
      ¬x.setAsideBeforeRestrictedPeriod) ∨
    x.termsRestrictOrAssetsRestrictedForEmployeeInConnectionWithPeriodOrSimilarMeasure)

theorem separate_restriction_survives (x : Protection) (v : Bool) :
    protectedAssets x = some v ↔
    x.employee.formerEmployee = x.employee.coveredFactsTestedAtTermination ∧
    (restrictedPeriod x.status).isSome ∧ (v = true ↔ TreatedAsProperty x) := by
  cases k : restrictedPeriod x.status <;> cases v <;>
    simp [protectedAssets,affectedAssets,coveredAtTime,TreatedAsProperty,k] <;> grind

def planEnding : RestrictedPeriod :=
  ⟨⟨2025,5,1⟩,true,false,false,some ⟨⟨2025,5,1⟩,⟨2025,11,1⟩,true⟩⟩
def beforePeriod (alsoRestricted : Bool) : Protection :=
  ⟨⟨true,true,true,true,false⟩,planEnding,true,true,true,alsoRestricted,false⟩
end TaxLaw.RetirementLaw

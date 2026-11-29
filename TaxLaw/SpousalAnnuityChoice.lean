import TaxLaw.RemedyingPlanExcess
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Survivor)
open California (Date)

/-- Usual joint and survivor annuity and notice window. Late
    explanations under §417(a)(7) have a separate extension test. -/
def jointTerms (q : Survivor) : Option (Nat × Bool) :=
  if q.electedDate.valid && q.annuityStarts.valid && EmployeePlan.survivorForm q then
    some (EmployeePlan.alternativeBP q,EmployeePlan.forego q)
  else none

def SpousalConsent (q : Survivor) :=
    q.sameSpouse ∧
    ((q.consentWrittenWitnessedAcknowledged ∧ q.beneficiaryLockedOrSpouseExpresslyAllowsChange) ∨
      q.representativeSatisfiedConsentUnobtainable)

def OrdinaryWaiver (q : Survivor) :=
   SpousalConsent q ∧ q.requiredExplanationAndElectionUnrevoked ∧
   q.electedDate.stamp ≤ q.annuityStarts.stamp ∧
   q.annuityStarts.stamp ≤ (California.Statute.plusDays 179 q.electedDate).stamp

theorem waiver_and_optional_form (x : Survivor) (v : Nat × Bool) :
    jointTerms x=some v ↔ x.electedDate.valid ∧ x.annuityStarts.valid ∧
    x.lifetimeActuarialEquivalence ∧ 5000 ≤ x.survivorBP ∧ x.survivorBP ≤ 10000 ∧
    (x.survivorBP < 7500 → v.1=7500) ∧ (7500 ≤ x.survivorBP → v.1=5000) ∧
    (v.2 ↔ OrdinaryWaiver x) := by
  have ok : EmployeePlan.forego x ↔ OrdinaryWaiver x := by
    simp [EmployeePlan.forego,EmployeePlan.consent,OrdinaryWaiver,SpousalConsent];grind
  cases v
  simp [jointTerms,EmployeePlan.survivorForm,EmployeePlan.alternativeBP,←ok];grind

/-- The unwaived minimum end of an extended election period and
    eligibility to waive the 30-day condition. Use elapsed ordinal
    days. Authority to give a late explanation is a separate fact. -/
structure DelayedNotice where
  starting : Nat
  explained : Nat
  commences : Nat
  lateNoticeAuthorized : Bool
  permitsWaiver : Bool
  electionAndConsent : Bool
  deriving Repr, ToJson, FromJson

def delayedTerms (x : DelayedNotice) : Option (Nat × Bool) :=
  if x.starting < x.explained && !x.lateNoticeAuthorized then none
  else some (if x.starting<x.explained then x.explained+30 else x.starting,
             x.permitsWaiver && x.electionAndConsent && x.explained+7<x.commences)

theorem seven_days_strict (x : DelayedNotice) (v : Nat × Bool) :
    delayedTerms x=some v ↔
      ((x.explained≤x.starting ∧ v.1=x.starting) ∨
       (x.explained>x.starting ∧ x.lateNoticeAuthorized ∧ v.1=x.explained+30)) ∧
      (v.2 ↔ x.permitsWaiver ∧ x.electionAndConsent ∧ x.commences ≥ x.explained+8) := by
  cases v
  simp [delayedTerms];grind

def survivor75 (same : Bool) : Survivor :=
  ⟨true,7500,⟨2025,2,3⟩,⟨2025,8,1⟩,true,same,true,true,false⟩
end TaxLaw.RetirementLaw

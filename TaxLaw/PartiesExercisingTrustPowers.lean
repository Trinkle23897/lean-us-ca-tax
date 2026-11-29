import TaxLaw.AttributionAmongOwners
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Adverse)

/-- §672(c). Employer/control and family facts are legal
    classifications. "family" here means father, mother, issue,
    brother or sister. Rebuttal affects the presumption of
    subservience but does not erase the relationship. -/
inductive Connection where
  | spouse (livingTogether : Bool)
  | family | employee | companyOrEmployeeWithSignificantVotingControl
  | subordinateWhereGrantorExecutive | other
  deriving DecidableEq, Repr, ToJson, FromJson

def related : Connection → Bool
  | .other => false
  | .spouse lives => lives
  | _ => true

structure Consent where
  beneficialInterest : Bool
  generalPowerOfAppointment : Bool
  interestSubstantial : Bool
  adverselyAffectedByActOrOmission : Bool
  relationship : Connection
  disprovedByPreponderance : Bool
  deriving Repr, ToJson, FromJson

def testConsent (c : Consent) : Adverse :=
  ⟨(c.beneficialInterest || c.generalPowerOfAppointment) && c.interestSubstantial,c.adverselyAffectedByActOrOmission,
    related c.relationship,c.disprovedByPreponderance⟩

def whoApproves (x : Consent) :=
  let a := testConsent x
  (TrustIncome.adverse a,!TrustIncome.adverse a && related x.relationship,TrustIncome.subordinate a)

theorem survives_rebuttal (x : Consent) (v : Bool × Bool × Bool) :
   some (whoApproves x)=some v ↔
     (v.1 ↔ (x.beneficialInterest ∨ x.generalPowerOfAppointment) ∧
               x.interestSubstantial ∧ x.adverselyAffectedByActOrOmission) ∧
     (v.2.1 ↔ ¬v.1 ∧ x.relationship≠.other ∧ x.relationship≠.spouse false) ∧
     (v.2.2 ↔ v.2.1 ∧ ¬x.disprovedByPreponderance) := by
  have r : related x.relationship ↔ x.relationship≠.other ∧ x.relationship≠.spouse false := by
    cases x.relationship <;> simp [related]
  obtain ⟨_,_,_⟩ := v
  simp [whoApproves,TrustIncome.adverse,TrustIncome.subordinate,testConsent,←r];grind

structure Power672 where
  heldByGrantor : Bool
  holderSpouseAtCreation : Bool
  divorcedOrLegallySeparatedAtCreation : Bool
  marriedAfterAndPeriodAfterMarriage : Bool
  subjectToNoticeOrWaiting : Bool
  deriving Repr, ToJson, FromJson

def spouseAlso (x : Power672) :=
  (x.heldByGrantor || (x.holderSpouseAtCreation && !x.divorcedOrLegallySeparatedAtCreation) ||
   x.marriedAfterAndPeriodAfterMarriage, x.heldByGrantor)

theorem spouse_and_section_645 (x : Power672) (v : Bool × Bool) :
   some (spouseAlso x)=some v ↔ v.2=x.heldByGrantor ∧
    (v.1 ↔ v.2 ∨ (x.holderSpouseAtCreation ∧ ¬x.divorcedOrLegallySeparatedAtCreation) ∨
                        x.marriedAfterAndPeriodAfterMarriage) := by
  cases v
  simp [spouseAlso];grind

theorem notice_does_not_remove_power (x : Power672) :
   spouseAlso {x with subjectToNoticeOrWaiting := true} = spouseAlso x := rfl
end TaxLaw.FiduciaryLaw

import TaxLaw.CompanyLifeClaims
namespace TaxLaw.ProtectedLaw
open Lean
open Proceeds California
-- §101(j)(3), (5). A master policy with separate accounting
-- is examined per covered life. A joint policy needs both lives.
inductive Relation
 | actualBusiness | related267bOr707b1 | commonControl52ab | unrelated
 deriving DecidableEq,Repr,ToJson,FromJson
inductive Position
 | employee | officer | director | highlyPaid414q | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure PolicySubject where
 ownerEngagedInBusiness : Bool
 directOrIndirectBeneficiary : Relation
 employerAtIssue : Relation
 coveredCitizensOrResidentsAndRoles : List (Bool × Position)
 eligibleSingleLifeOrSeparatelyAccountedUnderMaster : Bool
 deriving Repr,ToJson,FromJson
def involved (s : PolicySubject) : Option Bool :=
 if !s.eligibleSingleLifeOrSeparatelyAccountedUnderMaster || s.coveredCitizensOrResidentsAndRoles.length != 1 then none
 else some (s.ownerEngagedInBusiness && s.directOrIndirectBeneficiary != .unrelated &&
   s.employerAtIssue != .unrelated &&
   s.coveredCitizensOrResidentsAndRoles.any (fun (cit,p) => cit && p != .other))
theorem covered_person (x : PolicySubject) (v : Bool) :
 involved x=some v ↔ x.eligibleSingleLifeOrSeparatelyAccountedUnderMaster ∧
 x.coveredCitizensOrResidentsAndRoles.length=1 ∧ (v=true ↔
   x.ownerEngagedInBusiness ∧ x.employerAtIssue≠.unrelated ∧
   x.directOrIndirectBeneficiary≠.unrelated ∧
   ∃ a∈x.coveredCitizensOrResidentsAndRoles, a.1=true ∧ a.2≠.other) := by
 simp [involved,ExclusionLaw.sameAnswer v];grind

-- Notice 2009-48 Q-4, 9, 12, 13. Date-only comparison on
-- different days. Same-day actions require evidence of order.
-- A no-challenge assurance is separate from actual compliance.
structure CoverageNotice where
 application : Date
 firstCovered : Date
 formalIssue : Date
 intentMaximumAndBeneficiaryNotifiedInWriting : Bool
 consentInWritingIncludingContinuation : Bool
 executed : Date
 anyTerminationBeforeOrAtLaterOfThree : Bool
 aggregateFace : Nat
 permittedFace : Nat
 goodFaithProcess : Bool
 inadvertent : Bool
 discoveredAndFullyFixedByReturnDeadlineForIssueYear : Bool
 writtenConsentObtainedBeforeDeath : Bool
 deriving Repr,ToJson,FromJson
def consentClock (x : CoverageNotice) :=
 max x.formalIssue.stamp (max x.application.stamp x.firstCovered.stamp)
def noticeStatus (x : CoverageNotice) : Option (Bool × Bool) :=
 let due:=ISO.afterMonths x.executed 12
 let n:=consentClock x
 if !x.application.valid || !x.firstCovered.valid || !x.formalIssue.valid || !x.executed.valid ||
    !due.valid || x.executed.stamp==n then none
 else
  let valid:=x.intentMaximumAndBeneficiaryNotifiedInWriting && x.consentInWritingIncludingContinuation &&
    x.executed.stamp<n && n<due.stamp && !x.anyTerminationBeforeOrAtLaterOfThree && x.aggregateFace≤x.permittedFace
  some (valid,!valid && x.goodFaithProcess && x.inadvertent &&
               x.discoveredAndFullyFixedByReturnDeadlineForIssueYear && x.writtenConsentObtainedBeforeDeath)
theorem preissue_or_inadvertent (x : CoverageNotice) (v : Bool × Bool) :
 noticeStatus x=some v ↔
 x.application.valid ∧ x.firstCovered.valid ∧ x.formalIssue.valid ∧ x.executed.valid ∧
 (ISO.afterMonths x.executed 12).valid ∧ x.executed.stamp≠consentClock x ∧
 (v.1=true ↔ x.intentMaximumAndBeneficiaryNotifiedInWriting ∧ x.consentInWritingIncludingContinuation ∧
  x.executed.stamp<consentClock x ∧ (ISO.afterMonths x.executed 12).stamp>consentClock x ∧
  ¬x.anyTerminationBeforeOrAtLaterOfThree ∧ x.permittedFace≥x.aggregateFace) ∧
 (v.2=true ↔ ¬v.1 ∧ x.inadvertent ∧ x.goodFaithProcess ∧
       x.discoveredAndFullyFixedByReturnDeadlineForIssueYear ∧ x.writtenConsentObtainedBeforeDeath) := by
 rcases v with ⟨a,b⟩
 simp [noticeStatus,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
def standConsent (day : Nat) : CoverageNotice :=
 ⟨⟨2025,6,1⟩,⟨2025,6,day⟩,⟨2025,6,2⟩,true,true,⟨2024,6,30⟩,false,300000,400000,true,false,false,true⟩
end TaxLaw.ProtectedLaw

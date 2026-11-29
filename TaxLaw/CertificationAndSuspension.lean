import TaxLaw.AuditOfEmployerGroup
namespace TaxLaw.DefinitionLaw
open Lean
open Conform (Application qualifications publishNameAddress)
deriving instance Repr,ToJson,FromJson for Application
inductive Status where
 | applicant | active | suspended | revoked
 deriving Repr,DecidableEq,ToJson,FromJson
structure ReviewAgency where
  application : Application
  effectiveStatus : Status
  satisfiesBondAndReviewForGroup : Bool
  meetsAccountingReportingPaymentsAndDeposits : Bool
  secretaryDeterminedNoncompliance : Bool
  contractSignedDuringSuspension : Bool
  deriving Repr,ToJson,FromJson
structure Certification where
  meetsB : Bool
  ongoingNow : Bool
  authorityUnderD : Bool
  publishIdentity : Bool
  contractNotBarredByThisStatus : Bool
  deriving Repr,DecidableEq,ToJson
def holdsFor (p : Status) (enteredDuringSuspension : Bool) :=
  (p==.active || p==.suspended) && !enteredDuringSuspension
def evaluation (x : ReviewAgency) : Option Certification :=
 let a:=x.application
 if !a.applied || a.secretaryCertified != (x.effectiveStatus != .applicant) ||
     a.suspendedOrRevoked != (x.effectiveStatus==.suspended || x.effectiveStatus==.revoked) then none else
 let ongoing:=qualifications a && x.satisfiesBondAndReviewForGroup &&
               x.meetsAccountingReportingPaymentsAndDeposits
 some ⟨qualifications a,ongoing,a.secretaryCertified && x.secretaryDeterminedNoncompliance,
      publishNameAddress a,holdsFor x.effectiveStatus x.contractSignedDuringSuspension⟩
def RequirementsB (a : Application) :=
 a.statusBackgroundExperienceLocationAudits ∧ a.agreesBondReview ∧ a.agreesReporting ∧
 a.accrualOrApproved ∧ a.agreesPeriodicVerification ∧ a.agreesTimelyWrittenNotice
theorem certification_and_action (x : ReviewAgency) (v : Certification) :
 evaluation x=some v ↔ x.application.applied ∧
   (x.application.secretaryCertified=true ↔ x.effectiveStatus≠.applicant) ∧
   (x.application.suspendedOrRevoked=true ↔ x.effectiveStatus=.suspended ∨ x.effectiveStatus=.revoked) ∧
   (v.meetsB=true ↔ RequirementsB x.application) ∧
   (v.ongoingNow=true ↔ v.meetsB ∧ x.satisfiesBondAndReviewForGroup ∧ x.meetsAccountingReportingPaymentsAndDeposits) ∧
   (v.authorityUnderD=true ↔ x.application.secretaryCertified ∧ x.secretaryDeterminedNoncompliance) ∧
   (v.publishIdentity=true ↔ x.effectiveStatus≠.applicant) ∧
   (v.contractNotBarredByThisStatus=true ↔ ¬x.contractSignedDuringSuspension ∧
      (x.effectiveStatus=.active ∨ x.effectiveStatus=.suspended)) := by
 have q : qualifications x.application=true ↔ RequirementsB x.application := by
    simp [qualifications,RequirementsB,and_assoc]
 rw [←q,←Bool.eq_iff_iff]
 unfold evaluation publishNameAddress holdsFor;cases v;grind

def suspension (newContract : Bool) : ReviewAgency :=
 ⟨⟨true,true,true,true,true,true,true,true,true⟩,.suspended,false,true,true,newContract⟩
end TaxLaw.DefinitionLaw

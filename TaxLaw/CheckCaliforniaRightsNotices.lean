import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive AgencyCommunication where
  | initialAudit | proposedAdditionalLiability | subsequentAmountDue | substantiveNotice
  | mailedAnnualTaxOrFeeInformationBulletinForThisPart | annualMailedIndividualOrCorporateTaxBooklet
  | otherTaxBooklet | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure RightsNotice where
  account : Account
  communication : AgencyCommunication
  statementAppropriateInNotice : Bool
  deriving Repr, ToJson, FromJson

structure StatementDuty where
  publishConciseCompletePlainStatementOfProcessRemediesRightsAndDutiesOfBothParties : Bool
  includeStatementHere : Bool
  adviseCopiesOfStateOrFederalReturnsRelatedToFederalAuditMayBeRequested : Bool
  deriving Repr, DecidableEq, ToJson

def statementRun (p : Account) (x : RightsNotice) : Outcome StatementDuty :=
  let m := x.communication
  let notice := m == .initialAudit || m == .proposedAdditionalLiability ||
    m == .subsequentAmountDue || m == .substantiveNotice
  let annual := if p == .income then m == .annualMailedIndividualOrCorporateTaxBooklet
    else m == .mailedAnnualTaxOrFeeInformationBulletinForThisPart
  ordinaryWhen (p == x.account)
    ⟨true,annual || (notice && x.statementAppropriateInNotice),
      p == .income && (m == .annualMailedIndividualOrCorporateTaxBooklet || m == .otherTaxBooklet)⟩

def statementLaw (p : Account) (x : RightsNotice) : Outcome StatementDuty → Prop :=
  effectLaw (x.account = p) fun r =>
    r.publishConciseCompletePlainStatementOfProcessRemediesRightsAndDutiesOfBothParties ∧
    (r.includeStatementHere ↔
      (x.statementAppropriateInNotice ∧ x.communication ∈ [AgencyCommunication.substantiveNotice,.initialAudit,
         .proposedAdditionalLiability,.subsequentAmountDue]) ∨
      (p = .income ∧ x.communication = .annualMailedIndividualOrCorporateTaxBooklet) ∨
      (p ≠ .income ∧ x.communication = .mailedAnnualTaxOrFeeInformationBulletinForThisPart)) ∧
    (r.adviseCopiesOfStateOrFederalReturnsRelatedToFederalAuditMayBeRequested ↔
       x.communication ∈ [AgencyCommunication.otherTaxBooklet,.annualMailedIndividualOrCorporateTaxBooklet] ∧ p = .income)

theorem statement_agrees (p : Account) (x : RightsNotice) (y : Outcome StatementDuty) :
    statementRun p x = y ↔ statementLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c⟩
    rw [StatementDuty.mk.injEq,bool_equivalence _ b,bool_equivalence _ c]
    simp; grind

def statement (p : Account) : Rule :=
  let publication := if p == .income then .annualMailedIndividualOrCorporateTaxBooklet
    else AgencyCommunication.mailedAnnualTaxOrFeeInformationBulletinForThisPart
  rule (statementLaw p) (statementRun p) (statement_agrees p) ⟨p,publication,false⟩

inductive HearingForum where
  | protestBeforeAuditorOrLegalStaff | protestBeforeHearingOfficer
  | appealsReviewBeforeIndependentStaffAttorney | appealsReviewBeforeIndependentSupervisingTaxAuditor
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

def entitledForums : Account → List HearingForum
  | .sales => [.protestBeforeHearingOfficer]
  | .income => [.protestBeforeAuditorOrLegalStaff]
  | _ => [.appealsReviewBeforeIndependentStaffAttorney,.appealsReviewBeforeIndependentSupervisingTaxAuditor]

structure Conference where
  account : Account
  forum : HearingForum
  reasonableTime : Bool
  atAgencyOffice : Bool
  convenientOfficePossible : Bool
  officeConvenientToParticipant : Bool
  advanceNoticeOfRecording : Bool
  recorded : Bool
  informedInAdvanceOfRightToBringAgent : Bool
  deriving Repr, ToJson, FromJson

inductive AdviserRight where
  | attorneyAccountantOrOtherDesignatedAgent | designatedAgent
  deriving Repr, DecidableEq, ToJson

structure ConferenceSafeguards where
  timeAndPlaceComply : Bool
  advanceNoticeConditionForRecordingMet : Bool
  entitledToCopyOfRecording : Bool
  mayHavePresent : AdviserRight
  priorWarningOfAgentRightOwed : Bool
  deriving Repr, DecidableEq, ToJson

def conferenceRun (p : Account) (x : Conference) : Outcome ConferenceSafeguards :=
  let convenient := x.officeConvenientToParticipant || (p == .income && !x.convenientOfficePossible)
  ordinaryWhen (p == x.account && (entitledForums p).contains x.forum)
    ⟨x.reasonableTime && x.atAgencyOffice && convenient,x.advanceNoticeOfRecording,x.recorded,
      if p == .income then .designatedAgent else .attorneyAccountantOrOtherDesignatedAgent,
      !x.informedInAdvanceOfRightToBringAgent⟩

def conferenceLaw (p : Account) (x : Conference) : Outcome ConferenceSafeguards → Prop :=
  effectLaw (x.forum ∈ entitledForums p ∧ x.account = p) fun r =>
    (r.timeAndPlaceComply ↔ x.atAgencyOffice ∧ x.reasonableTime ∧
      ((p ≠ .income ∨ x.convenientOfficePossible) → x.officeConvenientToParticipant)) ∧
    (r.advanceNoticeConditionForRecordingMet = x.advanceNoticeOfRecording) ∧
    (r.entitledToCopyOfRecording = x.recorded) ∧
    ((p = .income ∧ r.mayHavePresent = .designatedAgent) ∨
      (p ≠ .income ∧ r.mayHavePresent = .attorneyAccountantOrOtherDesignatedAgent)) ∧
    (r.priorWarningOfAgentRightOwed ↔ ¬x.informedInAdvanceOfRightToBringAgent)

theorem conference_agrees (p : Account) (x : Conference) (y : Outcome ConferenceSafeguards) :
    conferenceRun p x = y ↔ conferenceLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c,d,e⟩
    rw [ConferenceSafeguards.mk.injEq,bool_equivalence _ a,bool_equivalence _ e]
    simp; grind

def conferenceExample (p : Account) : Conference :=
  ⟨p,(entitledForums p).headD .other,true,true,false,false,false,true,true⟩

def conference (p : Account) : Rule :=
  rule (conferenceLaw p) (conferenceRun p) (conference_agrees p) (conferenceExample p)

theorem recording_without_notice_still_has_copy_right :
    conferenceRun .income (conferenceExample .income) = .ordinary ⟨true,false,true,.designatedAgent,false⟩ ∧
    conferenceRun .sales (conferenceExample .sales) =
      .ordinary ⟨false,false,true,.attorneyAccountantOrOtherDesignatedAgent,false⟩ ∧
    statementRun .income ⟨.income,.annualMailedIndividualOrCorporateTaxBooklet,false⟩ = .ordinary ⟨true,true,true⟩ :=
    by decide +kernel

end TaxLaw.CheckCalifornia

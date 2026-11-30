import TaxLaw.TaxpayerSafeguards

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive Meeting where
  | appealsIndependentStaffAttorney | appealsIndependentSupervisingAuditor
  | ftbProtestBeforeAuditStaff | ftbProtestBeforeLegalStaff | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure Interview where
  kind : Meeting
  heldAt : Nat
  reasonableTime : Bool
  agencyOffice : Bool
  convenient : Bool
  convenienceImpossible : Bool
  recordingNoticeAt : Option Nat
  recorded : Bool
  copyAvailable : Bool
  representationNoticeAt : Option Nat
  deriving Repr, ToJson, FromJson

def protectedMeeting (ftb : Bool) (m : Meeting) :=
  if ftb then m == .ftbProtestBeforeAuditStaff || m == .ftbProtestBeforeLegalStaff
  else m == .appealsIndependentStaffAttorney || m == .appealsIndependentSupervisingAuditor
def locationComplies (ftb : Bool) (q : Interview) :=
  q.reasonableTime && q.agencyOffice && (q.convenient || (ftb && q.convenienceImpossible))
def atConference (q : Interview) (event : Option Nat) := event.any (· < q.heldAt)
def canRecord (q : Interview) := atConference q q.recordingNoticeAt && q.copyAvailable
def meetingSatisfies (ftb : Bool) (q : Interview) :=
  locationComplies ftb q && (!q.recorded || canRecord q) && atConference q q.representationNoticeAt
def meetingRows (src : String) (ftb : Bool) (q : Interview) : Plan Effect :=
  let covered := protectedMeeting ftb q.kind
  ⟨src,[
   [clause covered (meetingSatisfies ftb q) (.instruction "One or more required procedural protections are missing.")],
   [clause covered (locationComplies ftb q)
       (.instruction "Check reasonable time and a convenient agency office.")],
   [clause covered (¬canRecord q) (.instruction "Recording allowed with prior notice and right to a copy."),
    clause (covered ∧ q.recorded) False (.instruction "Taxpayer is entitled to a copy."),
    clause (covered ∧ q.recorded) (canRecord q) (.instruction "Recording lacks a required protection.")],
   [clause covered False (.instruction (if ftb then "Give prior notice of the right to a designated agent."
        else "Give prior notice of the right to an attorney, accountant or designated agent.")),
    clause covered (atConference q q.representationNoticeAt) (.instruction "Prior representation notice needed.")]]⟩

def lateRecordingNotice (ftb : Bool) : Interview :=
  ⟨if ftb then .ftbProtestBeforeAuditStaff else .appealsIndependentStaffAttorney,100,
   true,true,false,true,some 100,true,true,some 99⟩
theorem concurrent_notice_too_late (q : Interview) :
    canRecord {q with recordingNoticeAt := some q.heldAt} = false := by
  simp [canRecord,atConference]
theorem convenience_exception_for_protest :
    locationComplies true (lateRecordingNotice true) ∧
    locationComplies false (lateRecordingNotice false) = false := by decide +kernel

inductive Communication where
  | firstAudit | proposedAssessments | laterDue | substantive | annualMailedIssue | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure Message where
  kind : Communication
  appropriateForThisNotice : Bool
  simpleCompleteStatement : Bool
  federalAuditAlert : Bool
  deriving Repr, ToJson, FromJson
def requiredStatement (q : Message) :=
  q.kind == .annualMailedIssue || (q.kind != .other && q.appropriateForThisNotice)
def noticeRows (src : String) (ftb : Bool) (q : Message) : Plan Effect :=
  ⟨src,[[
    clause True False (.instruction "Prepare and publish brief, complete and nontechnical statements of procedures, remedies and both parties' rights and duties."),
    clause (requiredStatement q) q.simpleCompleteStatement (.instruction "Include the statement with this notice or annual mailing."),
    clause (ftb ∧ q.kind = .annualMailedIssue) q.federalAuditAlert
       (.instruction "Annual individual and corporate booklets must explain that state or federal returns related to a federal audit may be requested.")]]⟩

theorem annual_mailings_always_covered (q : Message) :
    requiredStatement {q with kind := .annualMailedIssue} = true := by simp [requiredStatement]

structure ContactProgram where
  evaluatesIndividualsContacts : Bool
  developedWithAdvocate : Bool
  implementedWithAdvocate : Bool
  reportedInAnnualReport : Bool
  deriving Repr, ToJson, FromJson
def contactDone (q : ContactProgram) :=
  q.evaluatesIndividualsContacts && q.developedWithAdvocate && q.implementedWithAdvocate
def contactRows (src : String) (ftb : Bool) (q : ContactProgram) : Plan Effect :=
  let need := [clause True False (Effect.instruction "Coordinate development and implementation of individual contact-performance review with the Advocate."),
               clause True (contactDone q) (Effect.instruction "Contact evaluation or coordination outstanding.")]
  ⟨src,if ftb then [need,[clause True q.reportedInAnnualReport
      (.instruction "Report implementation annually to the Legislature.")]] else [need]⟩
theorem implementation_also_required (q : ContactProgram) :
    contactDone {q with implementedWithAdvocate := false} = false := by simp [contactDone]

structure Education where
  newlyRegistered : Bool
  namedInAnnualReport : Bool
  auditOrComplianceStaff : Bool
  confusingFormProcedureRegulationOrLaw : Bool
  taxpayerErrorsFromConfusion : Bool
  electronicMediumUsed : Bool
  boardMemberIdentifiedByVoiceImageOrName : Bool
  controllerIdentifiedByVoiceImageOrName : Bool
  deriving Repr, ToJson, FromJson

def publicFace (p : Education) :=
  p.electronicMediumUsed &&
    (p.boardMemberIdentifiedByVoiceImageOrName || p.controllerIdentifiedByVoiceImageOrName)
def educationSteps (src : String) (ftb electronicBar : Bool) (p : Education) : Plan Effect :=
  let instruction := fun (test : Bool) text => [clause test False (Effect.instruction text)]
  let beginning := [
   instruction true (if ftb then "Develop and implement education in consultation with the Advocate."
                              else "Develop and implement education for at least the listed groups."),
   instruction (if ftb then p.namedInAnnualReport else p.newlyRegistered) "Include this group.",
   instruction p.auditOrComplianceStaff "Include audit and compliance staff."]
  let prevention := [
   instruction (p.confusingFormProcedureRegulationOrLaw && p.taxpayerErrorsFromConfusion)
     "Identify the confusing item causing taxpayer errors.",
   instruction (p.confusingFormProcedureRegulationOrLaw && p.taxpayerErrorsFromConfusion)
     "Act appropriately, including recommending remedial legislation."]
  let program := [
   instruction true "The education program must include each following strategy.",
   instruction true (if ftb then "Explain common errors and their avoidance or correction to §21006 groups in simple terms."
     else "Explain new registrants' duties and responsibilities by simple written communications."),
   instruction true (if ftb then "Join state and local small-business seminars and similar programs."
     else "Join federal, state and local agency seminars and similar programs."),
   instruction true (if ftb then "Revise materials to explain common taxpayer errors and their avoidance or correction simply."
     else "Revise materials explaining common nonconformance in simple terms."),
   instruction true (if ftb then "Continue audit staff education on new law, recurrent noncompliance and inconsistent administration."
     else "Continue audit and compliance staff education on new law, recurring noncompliance and inconsistent administration.")]
  let electronic := instruction (publicFace p) "Prohibit the member's or Controller's voice, picture or name in electronic media under this section."
  ⟨src,beginning ++ (if ftb then prevention else []) ++ program ++ (if electronicBar then [electronic] else [])⟩

theorem name_outside_electronic_rule (p : Education) :
    publicFace {p with electronicMediumUsed := false} = false := by simp [publicFace]

end TaxLaw.StateProcedureLaw

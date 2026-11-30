import TaxLaw.EarnedIncomeCreditNotices
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive OutreachUse where
  | notifyAvailability | estimateStateCredits | other | unused
  deriving Repr, DecidableEq, ToJson, FromJson
inductive OutreachReturnField where
  | nonfiling | claimedAsDependent | otherReturnField | federalTaxInformation
  deriving Repr, DecidableEq, ToJson, FromJson
structure OutreachExchange where
  department : OutreachDepartment
  individualReceivesSocialServiceBenefitsFromDepartment : Bool
  exchangeRequested : Bool
  participantInformationReceivedByFTB : Bool
  taxYearBegins : Date
  returnInformationRequested : Bool
  returnFields : List OutreachReturnField
  returnDisclosureMade : Bool
  participantDataUse : OutreachUse
  returnDataUse : OutreachUse
  keptConfidential : Bool
  departmentHasReceivedReturnData : Bool
  outreachReportYear : Nat
  findingsMeasureIncreasedCreditClaims : Bool
  reportedContactCount : Bool
  describedEveryProgramAndParameters : Bool
  responseCountKnown : Bool
  reportedResponseCount : Bool
  findingsSentToFTB : Option Date
  deriving Repr, ToJson, FromJson
def outreachParticipant (x : OutreachExchange) :=
  exchangeDepartment x.department && x.individualReceivesSocialServiceBenefitsFromDepartment
def mayRespondFTB (x : OutreachExchange) :=
  outreachParticipant x && x.taxYearBegins.valid && 2020 ≤ x.taxYearBegins.year && x.taxYearBegins.year < 2026 &&
    x.participantInformationReceivedByFTB && x.returnInformationRequested
def allowedReturnField (f : OutreachReturnField) := f == .nonfiling || f == .claimedAsDependent
def properReturnSet (x : OutreachExchange) :=
  mayRespondFTB x && x.returnFields.all allowedReturnField
def participantUseAllowed (u : OutreachUse) := u != .other
def returnUseAllowed (u : OutreachUse) := u == .notifyAvailability || u == .unused
def unauthorizedOutreach (x : OutreachExchange) :=
  let participant := x.participantInformationReceivedByFTB
  let returns := x.returnDisclosureMade || x.departmentHasReceivedReturnData
  ((participant || returns) && !x.keptConfidential) ||
    (participant && (!outreachParticipant x || !participantUseAllowed x.participantDataUse)) ||
    (returns && !returnUseAllowed x.returnDataUse) || (x.returnDisclosureMade && !properReturnSet x)
theorem no_federal_information_in_outreach (x : OutreachExchange) (h : properReturnSet x) :
    OutreachReturnField.federalTaxInformation ∉ x.returnFields := by
  simp only [properReturnSet,Bool.and_eq_true,List.all_eq_true] at h
  intro member
  have impossible := h.2 _ member
  cases impossible
def outreachReportComplete (x : OutreachExchange) :=
  x.findingsMeasureIncreasedCreditClaims && x.reportedContactCount &&
    x.describedEveryProgramAndParameters && (!x.responseCountKnown || x.reportedResponseCount)
def exchangeOutreachRows (src : String) (x : OutreachExchange) : Plan Effect :=
  let social := exchangeDepartment x.department
  let participant := outreachParticipant x
  let response := mayRespondFTB x
  let date : Date := ⟨x.outreachReportYear,1,1⟩
  let report := social && x.departmentHasReceivedReturnData
  let timely := x.findingsSentToFTB.any (fun d => d.valid && date.valid && d.stamp ≤ date.stamp)
  ⟨src,[
    [clause (participant && x.exchangeRequested) False (Effect.instruction "On request exchange participant information with FTB, including name, birth date, address, household or case ID and TIN or SSN."),
     clause (social || x.participantInformationReceivedByFTB) False
       (.instruction "Keep participant data confidential. Limit use to VITA, CalFile, both EITCs and other antipoverty credit outreach, and estimates of potential state credits.")],
    [clause response False (.instruction "Upon request FTB may disclose the limited return information to Social Services or Health Care Services under the 2020–2025 tax-year exception."),
     clause (x.returnInformationRequested && !response) False (.instruction "The requested response is outside this disclosure exception.")],
    [clause (properReturnSet x) False (.instruction "The proposed return fields fit the two-item list after FTB receives participant data."),
     clause (response && !properReturnSet x) False (.instruction "Exclude information outside the permitted list.")],
    directRow response "May disclose whether the participant did not file.",
    directRow response "May disclose whether the participant was claimed as a dependent.",
    directRow (response || report) "Return data must remain confidential and may be used only to inform people about availability of these services and credits.",
    directRow (social || x.returnDisclosureMade) "Never include federal tax information in this §19551.3 response.",
    [clause report False (.instruction "Report annually to FTB the outreach results and findings measuring increased federal and state antipoverty credit claims."),
     clause (report && date.valid) False (.deadline date),
     clause (report && timely && outreachReportComplete x) False (.instruction "Required annual findings timely supplied.")],
    directRow report "Include at least the statutory measurement items.",
    directRow report "Give the number of outreach contacts.",
    directRow report "Describe each outreach program and parameters.",
    directRow (report && x.responseCountKnown) "Include the number of individuals responding, if known.",
    directRow true "Use these program definitions throughout the exchange.",
    directRow true vitaDefinition,directRow true calFileDefinition,
    directRow participant "Individual receives program benefits administered by the covered department.",
    directRow (unauthorizedOutreach x) "Unauthorized use or disclosure of §19551.3 information is a misdemeanor under §19552."]⟩
def outreachResponse : OutreachExchange :=
  ⟨.healthCareServices,true,true,true,⟨2025,1,1⟩,true,[.nonfiling,.claimedAsDependent],true,
    .estimateStateCredits,.notifyAvailability,true,true,2026,true,true,true,false,false,some ⟨2025,12,28⟩⟩
theorem asymmetric_exchange_and_expiration :
    properReturnSet outreachResponse ∧ ¬unauthorizedOutreach outreachResponse ∧
    ¬mayRespondFTB {outreachResponse with taxYearBegins := ⟨2026,1,1⟩} ∧
    unauthorizedOutreach {outreachResponse with returnDataUse := .estimateStateCredits} ∧
    outreachReportComplete outreachResponse ∧
    ¬outreachReportComplete {outreachResponse with responseCountKnown := true} := by decide +kernel
end TaxLaw.StateProcedureLaw

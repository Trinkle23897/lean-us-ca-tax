import TaxLaw.HealthDisclosureLimits
import TaxLaw.InteragencyPurpose
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive DivisionNinePerson where
  | applicant | recipient | responsibleRelative | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AidEligibilityRequest where
  subject : DivisionNinePerson
  socialServicesDirectorOrDeputy : Bool
  federalLawAllows : Bool
  eligibilityEntitlementOrRelativeObligation : Bool
  inspectionYear : Nat
  recordYear : Nat
  requestedFTBInformation : Bool
  countyRequestsFromStateDirectorOrDeputy : Bool
  releaseByDirectorToDirectorOfCountyGivingAid : Bool
  obtainedUnderSection : Bool
  deriving Repr, ToJson, FromJson
def aidRecordAvailable (q : AidEligibilityRequest) :=
  q.subject != .other && q.federalLawAllows && q.eligibilityEntitlementOrRelativeObligation &&
    DataSharing.availableYear q.inspectionYear q.recordYear
def aidMailedNotice (q : AidEligibilityRequest) := q.subject != .other && q.requestedFTBInformation
def socialInspectionRows (src : String) (q : AidEligibilityRequest) : Plan Effect :=
  let allowed := aidRecordAvailable q
  let county := q.countyRequestsFromStateDirectorOrDeputy
  ⟨src,[
    directRow (allowed && q.socialServicesDirectorOrDeputy)
      "FTB may allow inspection, provide an abstract, or supply income items shown in the return or an investigation report.",
    directRow allowed "Current or preceding year within the Division 9 eligibility, entitlement or relative-obligation scope." ++
      directRow q.obtainedUnderSection "Use or disclose solely for that purpose.",
    directRow county "County may request records from Social Services director or deputy." ++
      directRow (allowed && county && q.releaseByDirectorToDirectorOfCountyGivingAid)
        "Director may release to the aid county director for the same limited purpose.",
    directRow (aidMailedNotice q) "Notify the subject by mail at the time of the request."]⟩
def aidInspectionExample : AidEligibilityRequest := ⟨.responsibleRelative,true,true,true,2025,2024,true,true,true,true⟩
theorem aid_out_of_year_notice :
    aidRecordAvailable aidInspectionExample ∧
    let q := {aidInspectionExample with recordYear := 2023}
    !aidRecordAvailable q ∧ aidMailedNotice q := by decide +kernel

structure UnearnedIncomeMatch where
  subject : DivisionNinePerson
  office : BenefitsOffice
  withinAnnualBudgetFunding : Bool
  identifiersReceived : Bool
  yearOfIncome : Nat
  mostRecentAvailableYear : Nat
  receivedUnearnedIncome : Bool
  payerTapeOrPaperConvertedByFTB : Bool
  exchangeComplete : Bool
  deriving Repr, ToJson, FromJson
def mustSubmitAidNames (q : UnearnedIncomeMatch) :=
  (q.subject == .applicant || q.subject == .recipient) &&
    (q.office == .socialServices || q.office == .healthCareServices) && q.withinAnnualBudgetFunding
def permitUnearnedMatch (q : UnearnedIncomeMatch) :=
  mustSubmitAidNames q && q.identifiersReceived && q.yearOfIncome == q.mostRecentAvailableYear &&
    q.receivedUnearnedIncome && q.payerTapeOrPaperConvertedByFTB
def aidMatchRows (src : String) (q : UnearnedIncomeMatch) : Plan Effect :=
  ⟨src,[directRow (mustSubmitAidNames q) "The department must inform FTB of names and SSNs.",
    directRow (permitUnearnedMatch q)
      "FTB may identify recipients and provide payee name, SSN and address, payer name, EIN, branch and address, income amount and type, and identifying account numbers.",
    directRow (q.identifiersReceived && q.exchangeComplete) "FTB must return all information received.",
    directRow true "Implement only to the extent funded in the annual Budget Act."]⟩
def unearnedMatchCase : UnearnedIncomeMatch := ⟨.recipient,.healthCareServices,true,true,2024,2024,true,true,true⟩
theorem aid_funding_and_year :
    permitUnearnedMatch unearnedMatchCase ∧ !permitUnearnedMatch {unearnedMatchCase with yearOfIncome := 2023} ∧
      !permitUnearnedMatch {unearnedMatchCase with withinAnnualBudgetFunding := false} := by decide +kernel

inductive StudentRelation where
  | applicantOrRecipient | parent (studentDependent : Bool) | spouse | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure StudentExchange where
  relation : StudentRelation
  signedMutualAuthorizationInApplication : Bool
  transmittedAsFTBPrescribes : Bool
  subjectReceivedByFTB : Bool
  stateReturn : Bool
  caAGIOrAdjustmentNecessaryForFederalAGI : Bool
  automatedItemNeededForAuthorizedProgram : Bool
  authorizationAudit : Bool
  unwarrantedDisclosureOrUseOfReply : Bool
  deriving Repr, ToJson, FromJson
def coveredStudentRecord (q : StudentExchange) :=
  q.signedMutualAuthorizationInApplication && q.relation != .other && q.relation != .parent false
def studentReturnReply (q : StudentExchange) :=
  coveredStudentRecord q && q.transmittedAsFTBPrescribes && q.subjectReceivedByFTB && q.stateReturn &&
    (q.caAGIOrAdjustmentNecessaryForFederalAGI || q.automatedItemNeededForAuthorizedProgram)
def studentInformationRows (src : String) (q : StudentExchange) : Plan Effect :=
  let allowed := coveredStudentRecord q
  let row := directRow
  ⟨src,[
    row allowed "California Student Aid Commission may give FTB names and SSNs annually on a signed application authorization.",
    row (allowed && q.relation == .applicantOrRecipient) "Student applicant or recipient.",
    row (allowed && q.relation == .parent true) "Parent of a dependent student.",
    row (allowed && q.relation == .spouse) "Spouse of student.",
    row allowed "Commission must use FTB's prescribed form and manner.",
    row (studentReturnReply q) "FTB may provide the authorized AGI and adjustments or needed automated state-return information.",
    row true "All application versions must include authorization. FTB may audit." ++
      row q.authorizationAudit "Processors grant access to needed records. Report all audit findings to the Commission.",
    row q.unwarrantedDisclosureOrUseOfReply "Commission or employee or officer misuse is a misdemeanor under section 19552."]⟩
def studentReturnExample : StudentExchange := ⟨.parent true,true,true,true,true,true,false,true,false⟩
theorem parent_authorization_and_dependency :
    studentReturnReply studentReturnExample ∧ !studentReturnReply {studentReturnExample with relation := .parent false} ∧
    !studentReturnReply {studentReturnExample with signedMutualAuthorizationInApplication := false} := by decide +kernel

structure ConservationCreditReport where
  year : Nat
  claimedYear : Nat
  qualified17053_30Or23630 : Bool
  amountClaimedCents : Nat
  wouldDiscloseTaxpayerReturnInformation : Bool
  consent37034 : Bool
  deriving Repr, ToJson, FromJson
def wildlifeCreditReport (p : ConservationCreditReport) :=
  p.year == p.claimedYear && p.qualified17053_30Or23630 &&
    (!p.wouldDiscloseTaxpayerReturnInformation || p.consent37034)
def wildlifeCreditRows (src : String) (p : ConservationCreditReport) : Plan Effect :=
  ⟨src,[directRow (wildlifeCreditReport p) "Within a reasonable time give the Wildlife Conservation Board the credit and needed bond fund, appropriation, department and local government allocation information." ++
       [clause (wildlifeCreditReport p) False (.cents p.amountClaimedCents)],
     directRow (p.wouldDiscloseTaxpayerReturnInformation && !p.consent37034) "Withhold absent Public Resources Code section 37034(a)(3) consent."]⟩
theorem conservation_report_without_consent :
    !wildlifeCreditReport ⟨2025,2025,true,70000,true,false⟩ ∧
    wildlifeCreditReport ⟨2025,2025,true,70000,false,false⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw

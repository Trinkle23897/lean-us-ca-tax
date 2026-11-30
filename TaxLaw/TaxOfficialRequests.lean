import TaxLaw.ReturnRecipients
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive TaxRequestOffice where
  | irsCommissioner | stateOfficial | localOfficial | multistateCommission
  | anotherState (properOfficerOrAuthorizedRepresentative incomeMeasuredTax : Bool) | mexico | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure TaxOfficialRequest where
  day : Date
  office : TaxRequestOffice
  forTaxPurposesOnly : Bool
  incomeReturnInspectionAbstractOrIncomeItem : Bool
  perjuryAffidavit : Bool
  specifiedTaxInvestigationInAffidavit : Bool
  ordinaryOfficialDutiesInAffidavit : Bool
  writtenAgreement : Bool
  subjectRequestsCopyOfInformation : Bool
  section19551_1ExchangeInstead : Bool
  formalNationalMexicanAndCaliforniaTaxAuthoritiesAgreement : Bool
  essentialToAdministration : Bool
  mexicanNationalSubject : Bool
  californiaResidentSubject : Bool
  deriving Repr, ToJson, FromJson
def affidavitValid (p : TaxOfficialRequest) :=
  p.perjuryAffidavit && p.specifiedTaxInvestigationInAffidavit && p.ordinaryOfficialDutiesInAffidavit
def binationalScope (p : TaxOfficialRequest) :=
  p.formalNationalMexicanAndCaliforniaTaxAuthoritiesAgreement && p.essentialToAdministration && p.forTaxPurposesOnly
def eligibleTaxOffice (q : TaxOfficialRequest) :=
  match q.office with
  | .anotherState authority tax => authority && tax
  | .mexico => binationalScope q && q.mexicanNationalSubject
  | .localOfficial => !q.section19551_1ExchangeInstead
  | .other => false
  | _ => true
def stateTaxShare (p : TaxOfficialRequest) :=
  p.day.valid && p.day.year ≥ 2019 && p.forTaxPurposesOnly && p.incomeReturnInspectionAbstractOrIncomeItem &&
    eligibleTaxOffice p && (affidavitValid p || (p.office != .localOfficial && p.writtenAgreement))
def officialTaxRows (src : String) (p : TaxOfficialRequest) : Plan Effect :=
  let applicable := p.day.valid && p.day.year ≥ 2019
  let localOffice := applicable && p.office == .localOfficial && !p.section19551_1ExchangeInstead
  let treaty := applicable && binationalScope p
  ⟨src,[directRow (stateTaxShare p) "FTB may allow inspection, return abstract or income item from a return or investigation, solely for tax purposes.",
    directRow localOffice "Require the affidavit. Give the subject a copy at request time." ++
      directRow (localOffice && p.subjectRequestsCopyOfInformation) "Make information obtained available to the subject." ++
      directRow (applicable && p.office == .localOfficial && p.section19551_1ExchangeInstead) "Apply section 19551.1 limits.",
    directRow treaty "Formal agreement of national Mexican officials with California Board of Equalization, FTB and EDD. Exchange essential tax administration information only." ++
      directRow (treaty && !p.mexicanNationalSubject) "Mexico may not receive this subject's data under that agreement." ++
      directRow (treaty && !p.californiaResidentSubject) "California may not receive this subject's data under that agreement.",
    directRow applicable "Operative for this request from January 1, 2019."]⟩
def binationalDemand : TaxOfficialRequest :=
  ⟨⟨2025,5,1⟩,.mexico,true,true,false,false,false,true,false,false,true,true,true,false⟩
theorem mexico_scope_and_local_oath :
    stateTaxShare binationalDemand ∧ !stateTaxShare {binationalDemand with mexicanNationalSubject := false} ∧
    !stateTaxShare {binationalDemand with office := .localOfficial} := by decide +kernel

inductive LocalBusinessField where
  | entityOrSoleOwner | address | identification | industry | start | cease | accountOrLicense | ownership | other
  deriving Repr, DecidableEq, ToJson, FromJson
def municipalTaxFields : List LocalBusinessField := [.entityOrSoleOwner,.address,.identification,.industry]
inductive OwnershipReportType where
  | businessCorporationPartnershipOrLLC | soleProprietorship | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure MunicipalCosts where
  executedFormalTaxDataAgreement : Bool
  agreementEachBearsCosts : Bool
  executedFirstYearPrepaymentAgreement : Bool
  executedAnnualReimbursementAgreement : Bool
  firstYearEquipmentProcessLaborAndOtherCents : Nat
  paidBeforeFTBIncurredCostsCents : Nat
  deriving Repr, ToJson, FromJson
def municipalPrepaid (x : MunicipalCosts) :=
  x.executedFirstYearPrepaymentAgreement && x.executedAnnualReimbursementAgreement &&
    x.paidBeforeFTBIncurredCostsCents ≥ x.firstYearEquipmentProcessLaborAndOtherCents
structure LocalTaxRecords where
  cityCountyOrBothTaxOfficial : Bool
  cost : MunicipalCosts
  addressInJurisdictionPerFTB : Bool
  reportsTradeOrBusinessIncome : Bool
  requestedFromFTB : List LocalBusinessField
  onlyTaxingAuthorityEmployees : Bool
  localEnforcementOrOtherAuthorizedUse : Bool
  completedSecurityQuestionnaireBeforeApproval : Bool
  allowsFTBSiteReview : Bool
  trainingAndSignedStatementsForAllWithAccess : Bool
  remainingBoardSafeguards : Bool
  actualOrSuspectedIncident : Bool
  hoursUntilNotification : Option Nat
  detailedReportOfIncidentAndParties : Bool
  receivedProtectedRecords : Bool
  recordsUnrecoverableBySpecifiedDeadline : Bool
  affidavitRequestForOtherInformation : Bool
  subjectRequestsInformation : Bool
  hasLicenseOrTaxProgram : Bool
  annualDataRequestedByFTB : Bool
  boardPerformance : DataSharing.Performance
  collectedByLocalProgram : List LocalBusinessField
  ownershipForm : OwnershipReportType
  applicableEIN : Bool
  ownerSSNKnown : Bool
  prescribedMachineReadableDelivery : Bool
  stateProposesUseBeyondEnforcementOrOtherAuthority : Bool
  deriving Repr, ToJson, FromJson
def exchangeSafeguards (p : LocalTaxRecords) :=
  p.onlyTaxingAuthorityEmployees && p.localEnforcementOrOtherAuthorizedUse &&
    p.completedSecurityQuestionnaireBeforeApproval && p.allowsFTBSiteReview &&
    p.trainingAndSignedStatementsForAllWithAccess && p.remainingBoardSafeguards
def localAgencyFacts (p : LocalTaxRecords) : DataSharing.City :=
  ⟨p.cost.executedFormalTaxDataAgreement,municipalPrepaid p.cost,
    p.cityCountyOrBothTaxOfficial && p.addressInJurisdictionPerFTB && p.reportsTradeOrBusinessIncome,
    !p.requestedFromFTB.isEmpty && p.requestedFromFTB.all municipalTaxFields.contains,exchangeSafeguards p,
    p.cityCountyOrBothTaxOfficial && p.hasLicenseOrTaxProgram,p.annualDataRequestedByFTB,p.boardPerformance,
    p.actualOrSuspectedIncident,p.hoursUntilNotification,p.detailedReportOfIncidentAndParties,true⟩
def localReciprocalDisclosure (q : LocalTaxRecords) :=
  DataSharing.reciprocalScope (localAgencyFacts q) && q.cost.agreementEachBearsCosts
def localTaxDataCase : LocalTaxRecords :=
  ⟨true,⟨true,true,false,false,300000,0⟩,true,true,[.address,.industry],true,true,true,true,true,true,
    true,some 24,true,true,true,false,false,true,true,.notForConfidentiality,
    [.entityOrSoleOwner,.address,.identification,.industry,.start,.ownership],.soleProprietorship,false,true,true,false⟩
theorem annual_duty_and_sensitive_fields :
    let q := localTaxDataCase
    localReciprocalDisclosure q ∧ !localReciprocalDisclosure {q with requestedFromFTB := [.start]} ∧
    DataSharing.annualDuty (localAgencyFacts q) ∧
    !DataSharing.annualDuty (localAgencyFacts {q with boardPerformance := .failedForOtherReason}) := by decide +kernel
theorem incident_and_training :
    let q := localTaxDataCase
    (DataSharing.localDuties (localAgencyFacts q)).timelyNoticeAndReportSatisfied = some true ∧
    (DataSharing.localDuties (localAgencyFacts {q with hoursUntilNotification := some 25})).timelyNoticeAndReportSatisfied = some false ∧
    !localReciprocalDisclosure {q with trainingAndSignedStatementsForAllWithAccess := false} := by decide +kernel
end TaxLaw.StateProcedureLaw

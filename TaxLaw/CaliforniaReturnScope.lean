import TaxLaw.FranchiseRightsAdministration
import TaxLaw.AgencyRecords
import TaxLaw.ReturnConfidentiality
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
inductive RevenuePart where
  | personalIncome | administration | rights | corporation | other
  deriving Repr, DecidableEq, ToJson, FromJson
def incomeAct (p : RevenuePart) :=
  p == .personalIncome || p == .administration || p == .corporation
inductive FiledDocumentType where
  | taxReturn | informationReturn | refundClaim | amendmentOrSupplement | supportingScheduleAttachmentOrList | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ReturnDataType where
  | identity | amountsNatureOrSources | examinationInvestigationOrProcessing
  | otherReturnOrLiabilityDeterminationData | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure StateReturnMaterial where
  statutoryPart : RevenuePart
  administrationManagementConductDirectionOrSupervision : Bool
  documentType : FiledDocumentType
  filedWithFTBForPersonEstateOrTrustUnderPart : Bool
  dataType : ReturnDataType
  receivedRecordedPreparedFurnishedOrCollectedByFTB : Bool
  filedOrFurnishedByOrForSubject : Bool
  deriving Repr, ToJson, FromJson
def isStateReturn (x : StateReturnMaterial) :=
  incomeAct x.statutoryPart && x.filedWithFTBForPersonEstateOrTrustUnderPart && x.documentType != .other
def isReturnInformation (x : StateReturnMaterial) :=
  incomeAct x.statutoryPart && x.receivedRecordedPreparedFurnishedOrCollectedByFTB && x.dataType != .other
def isSubjectInformation (x : StateReturnMaterial) :=
  isReturnInformation x && x.filedOrFurnishedByOrForSubject
def taxAdministrationAct (x : StateReturnMaterial) :=
  x.statutoryPart != .other && x.administrationManagementConductDirectionOrSupervision
def returnScopeRows (src : String) (x : StateReturnMaterial) : Plan Effect :=
  ⟨src,[directRow true "Apply the article's definitions.",
    directRow (isStateReturn x) "Covered return, amendment or supporting material.",
    directRow (isReturnInformation x) "Return information, including liability, offense and processing data.",
    directRow (isSubjectInformation x) "Taxpayer return information.",
    directRow (taxAdministrationAct x) "Tax administration includes Part 10.7."]⟩
def taxReportExample : StateReturnMaterial := ⟨.personalIncome,true,.refundClaim,true,.identity,true,true⟩
theorem rights_and_taxpayer_information :
    let x := taxReportExample
    isSubjectInformation x ∧ !isSubjectInformation {x with filedOrFurnishedByOrForSubject := false} ∧
    taxAdministrationAct {x with statutoryPart := .rights} ∧ !isStateReturn {x with statutoryPart := .rights} :=
  by decide +kernel

structure ReturnMisuse where
  accessInCurrentOrFormerDuty19542 : Bool
  part : RevenuePart
  confidentialInformation : Bool
  authorizedException : Bool
  willfulExamination : Bool
  unwarrantedDisclosureOrUse : Bool
  incidentKnownToFTB : Bool
  chargesForInspectionOrDisclosure : Bool
  deriving Repr, ToJson, FromJson
def criminalReturnMisuse (x : ReturnMisuse) :=
  x.accessInCurrentOrFormerDuty19542 && incomeAct x.part && x.confidentialInformation && !x.authorizedException &&
    (x.willfulExamination || x.unwarrantedDisclosureOrUse)
def taxpayerIncidentNotice (x : ReturnMisuse) :=
  Proceedings.caNotification (criminalReturnMisuse x && x.incidentKnownToFTB) x.chargesForInspectionOrDisclosure
def returnMisuseRows (src : String) (x : ReturnMisuse) : Plan Effect :=
  ⟨src,[directRow (criminalReturnMisuse x) "Willful unauthorized inspection, unwarranted disclosure or use is a misdemeanor.",
    directRow (taxpayerIncidentNotice x) "FTB shall notify the taxpayer of the incident."]⟩
theorem inspection_charge_notice (x : ReturnMisuse) (h : taxpayerIncidentNotice x) :
    criminalReturnMisuse x ∧ x.chargesForInspectionOrDisclosure := by
  simp [taxpayerIncidentNotice,Proceedings.caNotification] at h
  grind

inductive BusinessParticular where
  | returnActivityDetails | officialTitleNumberOrStart | taxYearFilingOrSignature | taxDueDateOrUnpaidTax
  | businessOrOfficerDirectorAddress | otherExtraneous | unknown
  deriving Repr, DecidableEq, ToJson, FromJson
structure BusinessInquiry where
  topic : BusinessParticular
  requestsEntitiesByName : Bool
  reasonToBelieveCommercialListUse : Bool
  deriving Repr, ToJson, FromJson
def isExtraneous (q : BusinessInquiry) := q.topic != .returnActivityDetails && q.topic != .unknown
def namedNoncommercial (q : BusinessInquiry) :=
  DataSharing.extraneous (isExtraneous q) q.requestsEntitiesByName q.reasonToBelieveCommercialListUse
def businessInquiryRows (src : String) (q : BusinessInquiry) : Plan Effect :=
  ⟨src,[directRow (q.topic == .returnActivityDetails) "Business affairs disclosed in the return." ++
        directRow (isExtraneous q) "Extraneous matter excluded from business affairs." ++
        [clause (q.topic == .unknown) False (.review "Classify under the nonexhaustive statutory examples.")],
    directRow (isExtraneous q && !namedNoncommercial q) "Disclosure barred." ++
      directRow (namedNoncommercial q) "Named request clears the commercial-list restriction. Check other applicable law."]⟩
theorem name_alone_insufficient :
    !namedNoncommercial ⟨.businessOrOfficerDirectorAddress,true,true⟩ ∧
    namedNoncommercial ⟨.officialTitleNumberOrStart,true,false⟩ := by decide +kernel

inductive StateLegalRepresentative where
  | attorneyGeneral | otherStateRepresentative | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CourtReturnEvidence where
  material : StateReturnMaterial
  access : DataSharing.Discovery
  representative : StateLegalRepresentative
  requiredReportOrReturnUnderThisPart : Bool
  deriving Repr, ToJson, FromJson
def coveredEvidence (x : CourtReturnEvidence) := isStateReturn x.material || isReturnInformation x.material
def proceedingDisclosure (x : CourtReturnEvidence) :=
  coveredEvidence x && DataSharing.proceedings x.access
def legalInspection (x : CourtReturnEvidence) :=
  coveredEvidence x && x.representative != .other && DataSharing.lawOffice x.access
def courtEvidenceRows (src : String) (x : CourtReturnEvidence) : Plan Effect :=
  let a := x.access
  let advisory := [clause (!a.allOtherLimitsAuthorityPurposeAndVersionIndependentlyConfirmed) False
    (Effect.review "Confirm recipient, other legal limits and applicable version before any disclosure.")]
  let judicial := src == "19545"
  let permitted := if judicial then proceedingDisclosure x else legalInspection x
  let byParty := a.taxpayerParty || (if judicial then a.ownLiabilityUnderProcedures
    else a.possibleTaxpayerParty || a.ownLiabilityUnderIncomeActs)
  let nexus := fun n : DataSharing.Nexus => if judicial then n == .direct else n != .none
  let base := [
    directRow permitted (if judicial then "Disclosure permitted in the judicial or administrative tax proceeding."
      else "Open to the state's legal representative for this tax matter.") ++ advisory,
    directRow (permitted && byParty) "Party or determination or collection of covered liability.",
    directRow (permitted && nexus a.treatmentOfItem) "Item treatment relates to the issue.",
    directRow (permitted && nexus a.relationToPartyTransaction && nexus a.transactionEffectOnIssue)
      "Transaction with the party relates to the material and affects resolution."]
  ⟨src,base ++ if judicial then [] else
    [directRow (x.representative == .attorneyGeneral && x.requiredReportOrReturnUnderThisPart &&
      a.agReturnNeededForEnforcementOfCharitablePurposeOrTrust) "Attorney General may inspect for trust or charitable-purpose enforcement."]⟩
def courtEvidenceCase (judicial : Bool) : CourtReturnEvidence :=
  ⟨taxReportExample,DataSharing.evidence (if judicial then .direct else .possible) .direct,.attorneyGeneral,true⟩
theorem return_transaction_nexus :
    proceedingDisclosure (courtEvidenceCase true) ∧ !proceedingDisclosure (courtEvidenceCase false) ∧
    legalInspection (courtEvidenceCase false) ∧ !legalInspection {(courtEvidenceCase true) with representative := .other} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw

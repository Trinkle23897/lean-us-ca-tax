import TaxLaw.FuelInformationExchange
import TaxLaw.ListedLicenseInformation
import TaxLaw.RegionalRefundOffsets
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

inductive ExaminationContract where
  | bradleyBurns | districtTax | localCharge | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure RegionalRecordAudit where
  agency : AllocatingAgency
  contract : ExaminationContract
  requestingResolutionOfLegislativeBody : Bool
  facts : TraderRights.LocalRecords
  complianceCostCents : Nat
  informationObtainedUnderB : Bool
  accessToTaxpayerRecordsOutsideContract : Bool
  officerOrEmployeeWithoutAuthorization : Bool := false
  actingForBoardOrWithAdministrativeDuty : Bool := false
  protectedBusinessOrReturnDetails : Bool := false
  limitedToPermit6066Registration6226Or1994Settlement19442 : Bool := false
  executive : Option ExecutiveInspection := none
  directInterest : Bool := false
  recipient : LiabilityRecipient := .other
  limitedToMeasureAndUnpaidOrCollectibleItems : Bool := false
  deriving Repr, ToJson, FromJson
def agencyRecordContract (sales : Bool) (x : RegionalRecordAudit) :=
  (cityOrCountyAgency x.agency || x.agency == .district) &&
    if sales then x.contract == .bradleyBurns || x.contract == .districtTax
    else x.contract == .localCharge
def designatedRecords (sales : Bool) (x : RegionalRecordAudit) :=
  agencyRecordContract sales x && x.requestingResolutionOfLegislativeBody &&
    x.facts.resolutionDesignatedAndRelevant && !x.accessToTaxpayerRecordsOutsideContract
def examinationOwed (sales : Bool) (x : RegionalRecordAudit) :=
  designatedRecords sales x && !x.officerOrEmployeeWithoutAuthorization && TraderRights.maySee x.facts
def forbidKeepingLocalFile (x : RegionalRecordAudit) :=
  x.informationObtainedUnderB && !x.facts.authorizedOfficerEmployee &&
    !x.officerOrEmployeeWithoutAuthorization && x.facts.contractExpired
def localRecordRows (src : String) (sales : Bool) (x : RegionalRecordAudit) : Plan Effect :=
  let r := x.facts
  let localAccess := examinationOwed sales x
  let executive := sales && x.executive.any (governorAccess true)
  let representative := unpaidDataMayPass true x.recipient x.directInterest x.limitedToMeasureAndUnpaidOrCollectibleItems
  let restricted := (x.actingForBoardOrWithAdministrativeDuty || x.informationObtainedUnderB) &&
    x.protectedBusinessOrReturnDetails && !x.limitedToPermit6066Registration6226Or1994Settlement19442
  let retention := directRow (forbidKeepingLocalFile x) "An outside contractor may not retain these records after the contract expires."
  let protection := if sales then [
    directRow (restricted && !localAccess && !executive && !representative)
      "Do not disclose the protected information or allow examination of these records.",
    retention,
    directRow x.executive.isSome "Check the executive order and any required reciprocal agreement." ++
      (x.executive.map (executiveRows true true)).getD []] else [retention]
  let contractor := designatedRecords sales x && !r.authorizedOfficerEmployee && !x.officerOrEmployeeWithoutAuthorization
  let require := fun (b : Bool) (d : String) =>
    [clause contractor False (Effect.instruction d),clause contractor b (.review "Required condition missing.")]
  let common := [
    directRow localAccess "Permit examination of records relevant to charges collected for this local jurisdiction under contract." ++
      [clause localAccess False (.instruction "Deduct compliance costs from the requesting government's revenues."),
       clause localAccess False (.cents x.complianceCostCents)] ++
      directRow x.accessToTaxpayerRecordsOutsideContract "The local inspection route grants no general access to individual taxpayer records.",
    directRow contractor "The resolution must certify all four conditions applicable to outside designees.",
    require (r.resolutionCertifiesContractExamination && !r.contractExpired) "Existing contract for examination.",
    require r.disclosureRestricted "Contract limits disclosure to officers or employees authorized by the resolution.",
    require r.consultingBar (if sales then "No retailer consulting during the contract." else "No seller consulting during the contract."),
    require r.retentionBarAfterExpiry "Contract prohibits retention after expiry.",
    directRow x.informationObtainedUnderB "Use only for contract collection or other governmental functions specified by resolution." ++
      directRow (x.informationObtainedUnderB && !r.localCollectionContractOrResolutionFunction)
        "Proposed use falls outside the statutory purposes.",
    directRow r.boardBelievesDisclosureOrUseViolation "The tax agency may impose reasonable protective conditions on access.",
    directRow representative "May provide limited liability items, amounts, interest and penalties to this directly interested person."]
  let international := if sales then [
    directRow true "Any exchange with Mexican tax officials requires a formal, essential tax-only agreement covering Mexico and BOE, FTB and EDD. California obtains data about California residents only. Mexico obtains data about Mexican nationals only."] else []
  ⟨src,protection ++ common ++ international⟩
def localRecordExample (sales : Bool) : RegionalRecordAudit :=
  { agency := .county, contract := if sales then .bradleyBurns else .localCharge,
    requestingResolutionOfLegislativeBody := true, facts := ⟨true,false,true,true,true,true,false,false,true⟩,
    complianceCostCents := 40000, informationObtainedUnderB := true, accessToTaxpayerRecordsOutsideContract := false }
theorem outside_designee_checks :
    let q := localRecordExample true
    let expired := {q with facts := {q.facts with contractExpired := true}}
    examinationOwed true q ∧ !examinationOwed false q ∧ !examinationOwed true expired ∧
    forbidKeepingLocalFile expired ∧ !examinationOwed true {q with facts := {q.facts with consultingBar := false}} ∧
    !forbidKeepingLocalFile {expired with officerOrEmployeeWithoutAuthorization := true} ∧
    !examinationOwed true {q with officerOrEmployeeWithoutAuthorization := true} ∧
    !governorRecipient true (.mexicanTaxOfficial true true true false) := by decide +kernel

structure SalesIncident where
  underThisPart : Bool
  recipientEmployeeOfficerOrAgency : Bool
  lawExpresslyPermits : Bool
  useToAdministerApplicableLaws : Bool
  confidentialInformation : Bool
  willfulUnauthorizedExamination : Bool
  unwarrantedDisclosure : Bool
  unwarrantedUse : Bool
  incidentKnown : Bool
  chargedForInspectionOrDisclosure : Bool
  deriving Repr, ToJson, FromJson
def incidentCrime (q : SalesIncident) :=
  q.recipientEmployeeOfficerOrAgency && q.underThisPart && !q.lawExpresslyPermits &&
    ((q.confidentialInformation && q.willfulUnauthorizedExamination) || q.unwarrantedDisclosure || q.unwarrantedUse)
def incidentNoticeDue (q : SalesIncident) :=
  incidentCrime q && q.incidentKnown && q.confidentialInformation && q.chargedForInspectionOrDisclosure
def salesIncidentRows (src : String) (q : SalesIncident) : Plan Effect :=
  ⟨src,[
    directRow (q.underThisPart && !q.lawExpresslyPermits && !q.useToAdministerApplicableLaws)
      "Use is limited to administering tax or other laws administered by the recipient." ++
    directRow (incidentCrime q) "The willful unauthorized inspection or unwarranted disclosure or use is a misdemeanor.",
    directRow (incidentNoticeDue q) "Board must notify the affected taxpayer of this known incident."]⟩
def salesIncidentExample : SalesIncident := ⟨true,true,false,false,true,true,false,false,true,true⟩
theorem taxpayer_notice_requires_charges (q : SalesIncident) (h : ¬q.chargedForInspectionOrDisclosure) :
    incidentNoticeDue q = false := by simp [incidentNoticeDue,h]
end TaxLaw.StateProcedureLaw

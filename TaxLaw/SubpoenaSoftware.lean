import TaxLaw.CaliforniaReturnScope
import TaxLaw.SoftwareRecords
import TaxLaw.BusinessDays
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive SoftwareComponent where
  | trainedReadableNonExecutableProgram | designDocumentation | customerCommunications
  | machineExecutable | userManual | otherRelatedMaterial | unrelated
  deriving Repr, ToJson, FromJson, DecidableEq
def softwareSource (m : SoftwareComponent) :=
  m == .trainedReadableNonExecutableProgram || m == .designDocumentation || m == .customerCommunications
def executableProgram (m : SoftwareComponent) := m == .machineExecutable || m == .userManual
structure SourceDemandFacts where
  item : SoftwareComponent
  accountingTaxPreparationComplianceOrPlanning : Bool
  subpoena : Option Date
  inquiryIntoOffenseUnder : RevenuePart
  acquiredOrDevelopedByTaxpayer : Bool
  acquiredOrDevelopedByRelated267Or707b : Bool
  primarilyForThatPersonsInternalUse : Bool
  ownerOrDeveloperToTaxpayerOrRelatedCommunication : Bool
  availableUnderOtherProvisionOf : RevenuePart
  canReasonablyVerifyFromBooks : Bool
  canReasonablyVerifyFromExecutableAndData : Bool
  portionIdentifiedWithReasonableSpecificity : Bool
  ftbWeighedNeedAboveRisk : Bool
  infeasibleWithoutExecutableAndData : Bool
  formalRequestForCodeAndDataToTaxpayer : Option Date
  formalRequestForExecutableToOwner : Option Date
  completeProvisionDate : Option Date
  ftbInternalUse : Bool
  deriving Repr, ToJson, FromJson
def requestPairDate (p : SourceDemandFacts) : Option Date := do
  let a ← p.formalRequestForCodeAndDataToTaxpayer
  let b ← p.formalRequestForExecutableToOwner
  guard (a.valid && b.valid && p.completeProvisionDate.all Date.valid)
  return if a.stamp ≤ b.stamp then b else a
def sourceDemandCriteria (x : SourceDemandFacts) (decision : Date) : Examination.Software :=
  let d := requestPairDate x
  let elapsed := (d.map (fun t => civilDay decision-civilDay t)).getD 0
  let supplied := x.completeProvisionDate.any fun z => d.any (fun day => civilDay z ≤ civilDay day+180)
  let internal := (x.acquiredOrDevelopedByTaxpayer || x.acquiredOrDevelopedByRelated267Or707b) &&
    x.primarilyForThatPersonsInternalUse
  ⟨softwareSource x.item && x.accountingTaxPreparationComplianceOrPlanning,
   x.inquiryIntoOffenseUnder != .other,internal,x.item == .customerCommunications && x.ownerOrDeveloperToTaxpayerOrRelatedCommunication,
   x.availableUnderOtherProvisionOf != .other,!x.canReasonablyVerifyFromBooks && !x.canReasonablyVerifyFromExecutableAndData,
   x.portionIdentifiedWithReasonableSpecificity,x.ftbWeighedNeedAboveRisk,x.infeasibleWithoutExecutableAndData,
   d.any (·.stamp ≤ decision.stamp),elapsed,supplied,false,false,false,x.ftbInternalUse⟩
def appliesSoftwareSubpoena (x : SourceDemandFacts) (issued : Date) :=
  issued.valid && issued.stamp > 19991010 && !x.ftbInternalUse
def sourceBarOn (x : SourceDemandFacts) (issued : Date) :=
  appliesSoftwareSubpoena x issued && (Examination.restriction (sourceDemandCriteria x issued)).sourceDemandBarHere
structure SoftwareAccess where
  heldInTaxpayerExamination : Bool
  custodyUnderPart : Bool
  approvedUseForThisExaminationProtestAppealCourtOrOffense : Bool
  accessNamesGivenInAdvanceInWritingToBoth : Bool
  secured : Bool
  removedFromOwner : Bool
  ownerPermissionOrCourtOrder : Bool
  ownerEquipmentForRequiredOnsiteAnalysis : Bool
  copiesNecessaryNumberedAndCertified : Bool
  periodEnded : Bool
  itemsReturnedStorageDeleted : Bool
  perjuryCertificatesFromAllWithAccess : Bool
  decompiledOrDisassembled : Bool
  nonStatePersonnelWithAccess : Bool
  suppliedWrittenNondisclosureAndTwoYearNondevelopmentAgreement : Bool
  deriving Repr, ToJson, FromJson
structure SoftwareProceeding where
  decisionDay : Date
  source : SourceDemandFacts
  acquired : Option Date
  enforcementUnderSubdivisionB : Bool
  courtProceedingToEnforceSoftwareSubpoena : Bool
  partyRequestedHearing : Bool
  access : SoftwareAccess
  deriving Repr, ToJson, FromJson
def currentSoftware (q : SoftwareProceeding) :=
  q.decisionDay.valid && !q.source.ftbInternalUse && q.source.item != .unrelated
def softwareInCustody (q : SoftwareProceeding) :=
  currentSoftware q && q.access.custodyUnderPart && q.acquired.any (fun d =>
    d.valid && d.stamp ≤ q.decisionDay.stamp && (d.stamp > 19991010 || q.decisionDay.stamp > 20000108))
def ownerAgreementParty (q : SoftwareProceeding) :=
  softwareInCustody q && q.access.heldInTaxpayerExamination && q.access.nonStatePersonnelWithAccess &&
    q.acquired.any (fun t => t.stamp > 19991010)
def softwareCustodySatisfied (q : SoftwareProceeding) :=
  let c := q.access
  c.approvedUseForThisExaminationProtestAppealCourtOrOffense && c.accessNamesGivenInAdvanceInWritingToBoth &&
    c.secured && (!softwareSource q.source.item ||
      (if c.removedFromOwner then c.ownerPermissionOrCourtOrder else c.ownerEquipmentForRequiredOnsiteAnalysis)) &&
    c.copiesNecessaryNumberedAndCertified && (!c.periodEnded ||
      (c.itemsReturnedStorageDeleted && c.perjuryCertificatesFromAllWithAccess)) &&
    !c.decompiledOrDisassembled &&
    (!c.nonStatePersonnelWithAccess || c.suppliedWrittenNondisclosureAndTwoYearNondevelopmentAgreement)
def sourceDemandExample : SourceDemandFacts :=
  ⟨.trainedReadableNonExecutableProgram,true,some ⟨2025,7,1⟩,.other,false,false,false,false,.other,
    false,false,false,true,true,some ⟨2025,1,1⟩,some ⟨2025,1,1⟩,none,false⟩
def softwareProceedingExample : SoftwareProceeding :=
  ⟨⟨2025,7,2⟩,sourceDemandExample,some ⟨2025,7,1⟩,true,true,true,
   ⟨true,true,true,true,true,false,false,true,true,false,false,false,false,true,true⟩⟩
theorem missing_executable_does_not_waive_risk :
    let x := sourceDemandExample
    sourceBarOn x ⟨2025,6,30⟩ ∧ !sourceBarOn x ⟨2025,7,1⟩ ∧
    sourceBarOn {x with ftbWeighedNeedAboveRisk := false} ⟨2025,7,1⟩ ∧
    sourceBarOn {x with completeProvisionDate := some ⟨2025,6,30⟩} ⟨2025,7,1⟩ := by decide +kernel
theorem custody_transition_and_owner :
    let p := softwareProceedingExample
    let old := {p with acquired := some ⟨1999,10,10⟩}
    ownerAgreementParty p ∧ !ownerAgreementParty old ∧ softwareInCustody old ∧
    !softwareInCustody {old with decisionDay := ⟨2000,1,8⟩} ∧
    softwareInCustody {old with decisionDay := ⟨2000,1,9⟩} ∧
    !softwareCustodySatisfied {p with access := {p.access with decompiledOrDisassembled := true}} := by decide +kernel
end TaxLaw.StateProcedureLaw

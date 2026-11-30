import TaxLaw.DutiesOnTransfer
import TaxLaw.ExaminingTaxableProperty
import TaxLaw.EntriesOnLocalRoll
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AssessorDisclosureQuestion where
  | ca408 (facts : AssessmentAccess)
  | ca409 (facts : AssessmentAccess)
  | ca408x2 (facts : AssessmentAccess)
  | ca408x3 (facts : AssessmentAccess)
  | ca408x4 (facts : AssessmentAccess)
  | ca408x1 (facts : ListedTransfer)
  deriving Repr, ToJson, FromJson

def assessorDisclosurePlan : AssessorDisclosureQuestion → Plan RegionalEffect
  | .ca408 x => officeRecordRows "408" x
  | .ca409 x => officeRecordRows "409" x
  | .ca408x2 x => officeRecordRows "408.2" x
  | .ca408x3 x => officeRecordRows "408.3" x
  | .ca408x4 x => officeRecordRows "408.4" x
  | .ca408x1 x => publicTransferRows "408.1" x

abbrev assessorDisclosureRule := readPlan assessorDisclosurePlan
theorem assessorDisclosure_cases (key : String) (x : AssessorDisclosureQuestion) (v : Judgments RegionalEffect) :
    resolve (assessorDisclosureRule key) x = some v ↔ permits (assessorDisclosureRule key) x v :=
  prescribed_effect _ _ _

inductive LocalAnnualStatementsQuestion where
  | ca441 (facts : AnnualStatement)
  | ca463 (facts : AnnualStatement)
  | ca441x5 (facts : FilingMedium)
  | ca442 (facts : ReportingCustodian)
  | ca443 (facts : ReportingCustodian)
  | ca452 (facts : Nat)
  | ca454 (facts : BusinessExamination)
  | ca462 (facts : BusinessExamination)
  | ca470 (facts : BusinessExamination)
  | ca465 (facts : CountyRetention)
  | ca467 (facts : Nat × Option California.Date × Bool × Bool)
  deriving Repr, ToJson, FromJson

def localAnnualStatementsPlan : LocalAnnualStatementsQuestion → Plan RegionalEffect
  | .ca441 x => propertyStatementRows "441" x
  | .ca463 x => propertyStatementRows "463" x
  | .ca441x5 x => mediumRows "441.5" x
  | .ca442 x => custodianRows "442" x
  | .ca443 x => custodianRows "443" x
  | .ca452 x => statementSpecRows "452" x
  | .ca454 x => fieldExaminationRows "454" x
  | .ca462 x => fieldExaminationRows "462" x
  | .ca470 x => fieldExaminationRows "470" x
  | .ca465 x => retentionRows "465" x
  | .ca467 x => publicConveyanceRows "467" x

abbrev localAnnualStatementsRule := readPlan localAnnualStatementsPlan
theorem localAnnualStatements_cases (key : String) (x : LocalAnnualStatementsQuestion) (v : Judgments RegionalEffect) :
    resolve (localAnnualStatementsRule key) x = some v ↔ permits (localAnnualStatementsRule key) x v :=
  prescribed_effect _ _ _

inductive CountyAuditSelectionQuestion where
  | ca469 (facts : LocalBusinessAudit)
  deriving Repr, ToJson, FromJson

def countyAuditSelectionPlan : CountyAuditSelectionQuestion → Plan AuditResult
  | .ca469 x => auditRows "469" x

abbrev countyAuditSelectionRule := readPlan countyAuditSelectionPlan
theorem countyAuditSelection_cases (key : String) (x : CountyAuditSelectionQuestion) (v : Judgments AuditResult) :
    resolve (countyAuditSelectionRule key) x = some v ↔ permits (countyAuditSelectionRule key) x v :=
  prescribed_effect _ _ _

inductive RecordingTransfersQuestion where
  | ca480 (facts : DirectChange)
  | ca480x3 (facts : DirectChange)
  | ca480x4 (facts : DirectChange)
  | ca480x1 (facts : EntityChange)
  | ca480x2 (facts : EntityChange)
  | ca480x5 (facts : PossessionReport)
  | ca480x6 (facts : PossessionReport)
  | ca480x7 (facts : LifeAccountTransfer)
  | ca480x8 (facts : UnrecordedProject)
  | ca482 (facts : OwnershipCharge)
  | ca483 (facts : RealEstateLaw.PetitionToAbate × Bool)
  deriving Repr, ToJson, FromJson

def recordingTransfersPlan : RecordingTransfersQuestion → Plan RegionalEffect
  | .ca480 x => directChangeRows "480" x
  | .ca480x3 x => directChangeRows "480.3" x
  | .ca480x4 x => directChangeRows "480.4" x
  | .ca480x1 x => entityChangeRows "480.1" x
  | .ca480x2 x => entityChangeRows "480.2" x
  | .ca480x5 x => landReportRows "480.5" x
  | .ca480x6 x => landReportRows "480.6" x
  | .ca480x7 x => lifeAccountRows "480.7" x
  | .ca480x8 x => unrecordedRows "480.8" x
  | .ca482 x => chargeRows "482" x
  | .ca483 x => appealOwnershipRows "483" x

abbrev recordingTransfersRule := readPlan recordingTransfersPlan
theorem recordingTransfers_cases (key : String) (x : RecordingTransfersQuestion) (v : Judgments RegionalEffect) :
    resolve (recordingTransfersRule key) x = some v ↔ permits (recordingTransfersRule key) x v :=
  prescribed_effect _ _ _

inductive LocalEscapedPropertyQuestion where
  | ca531 (facts : UndervaluedLocal)
  | ca531x6 (facts : UndervaluedLocal)
  | ca531x2 (facts : SubsequentPurchasers)
  | ca531x7 (facts : DeedOrAbandonment)
  | ca532x2 (facts : DeedOrAbandonment)
  | ca568 (facts : DeedOrAbandonment)
  | ca531x8 (facts : RollingEscape)
  | ca532 (facts : RollingEscape)
  | ca532x1 (facts : RollingEscape)
  | ca534 (facts : RollingEscape)
  | ca536 (facts : Nat × Nat)
  | ca538 (facts : AssessorChallenge)
  deriving Repr, ToJson, FromJson

def localEscapedPropertyPlan : LocalEscapedPropertyQuestion → Plan RegionalEffect
  | .ca531 x => localShortfallRows "531" x
  | .ca531x6 x => localShortfallRows "531.6" x
  | .ca531x2 x => subsequentBuyerRows "531.2" x
  | .ca531x7 x => lapseRows "531.7" x
  | .ca532x2 x => lapseRows "532.2" x
  | .ca568 x => lapseRows "568" x
  | .ca531x8 x => localClockRows "531.8" x
  | .ca532 x => localClockRows "532" x
  | .ca532x1 x => localClockRows "532.1" x
  | .ca534 x => localClockRows "534" x
  | .ca536 x => offsetExemptCostRows "536" x
  | .ca538 x => declaratoryAssessorRows "538" x

abbrev localEscapedPropertyRule := readPlan localEscapedPropertyPlan
theorem localEscapedProperty_cases (key : String) (x : LocalEscapedPropertyQuestion) (v : Judgments RegionalEffect) :
    resolve (localEscapedPropertyRule key) x = some v ↔ permits (localEscapedPropertyRule key) x v :=
  prescribed_effect _ _ _

inductive CompletingLocalRollQuestion where
  | ca405 (facts : LocalAssessee)
  | ca610 (facts : LocalAssessee)
  | ca613 (facts : LocalAssessee)
  | ca602 (facts : LocalRollEntry)
  | ca606 (facts : CountyMarket.Joined)
  | ca616 (facts : Nat)
  | ca619 (facts : RollIncrease)
  | ca620 (facts : RollIncrease)
  | ca621 (facts : RollIncrease)
  | ca619x2 (facts : RollIncrease)
  | ca647 (facts : DistrictRollRequest)
  deriving Repr, ToJson, FromJson

def completingLocalRollPlan : CompletingLocalRollQuestion → Plan RegionalEffect
  | .ca405 x => nameEntryRows "405" x
  | .ca610 x => nameEntryRows "610" x
  | .ca613 x => nameEntryRows "613" x
  | .ca602 x => rollContentRows "602" x
  | .ca606 x => jointParcelRows "606" x
  | .ca616 x => rollCompletionRows "616" x
  | .ca619 x => localIncreaseRows "619" x
  | .ca620 x => localIncreaseRows "620" x
  | .ca621 x => localIncreaseRows "621" x
  | .ca619x2 x => localIncreaseRows "619.2" x
  | .ca647 x => rollCopyRows "647" x

abbrev completingLocalRollRule := readPlan completingLocalRollPlan
theorem completingLocalRoll_cases (key : String) (x : CompletingLocalRollQuestion) (v : Judgments RegionalEffect) :
    resolve (completingLocalRollRule key) x = some v ↔ permits (completingLocalRollRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw

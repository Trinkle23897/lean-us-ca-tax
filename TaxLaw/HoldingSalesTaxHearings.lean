import TaxLaw.HarrisKatz
import TaxLaw.ManagedAudit
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure TraderRights
deriving instance Repr, ToJson, FromJson for TraderRights.Stay,Education,Notification,
  TraderRights.Evaluation,TraderRights.Hearing,TraderRights.Conduct
deriving instance Repr, ToJson, DecidableEq for Procedure.Duties

inductive ReportItem where
  | law | liability | industry | years | professionalHelp | filing
  | annualFullBoardHearingOfTaxpayersAndIndustries
  | changesToRulesOrStatutes | staffTraining | communicationAndEducation
  deriving Repr, ToJson, FromJson, DecidableEq

def reportRequirements : List ReportItem :=
  [.law,.liability,.industry,.years,.professionalHelp,.filing,
    .annualFullBoardHearingOfTaxpayersAndIndustries,.changesToRulesOrStatutes,.staffTraining,.communicationAndEducation]

def absentItems (reported : List ReportItem) :=
  reportRequirements.filter fun i => !reported.contains i

theorem report_item_absent (x : ReportItem) (data : List ReportItem) :
    x∈absentItems data ↔ x∉data := by
  have h : x∈reportRequirements := by cases x <;> simp [reportRequirements]
  simp [absentItems,h]

inductive RightsProceeding where
  | general (withinThisPart contraryContext betweenBoardAndTaxpayer : Bool)
  | stay (x : TraderRights.Stay) (pending : Bool)
  | educate (x : Education)
  | annual (reported : List ReportItem)
  | plain (kind : Notification) (appropriate : Bool)
  | evaluation (x : TraderRights.Evaluation)
  | contacts (coordinatedWithAdvocate evaluateIndividualContact annualReportToLegislature : Bool)
  | duration (petitionOrRefund : Bool) (daysTaken standardDays : Nat)
  | protest (x : TraderRights.Hearing)
  | conduct (x : TraderRights.Conduct)
  deriving Repr, FromJson, ToJson

inductive RightsInstruction where
  | outside | citation (title : String)
  | correctLiabilityAllowInquiryAndEvidence
  | boardAdministers (defaultScope : Bool)
  | advocateDuties (office : Procedure.Duties) (newLastDay taxAdditions : Nat)
  | education (requiredGroups : Bool) (means : List String) (mediaBreach : Bool)
  | incompleteInAnnualReview (missing : List ReportItem)
  | publishAndExplain (duty : String) (supplyWithNotice : Bool)
  | certifyAnnually (prohibited : Bool)
  | employeeReview (conforms : Bool)
  | cooperativePlan (byDate : Nat) (specialReview : Bool)
  | protestRequirementsMet (ok : Bool)
  | subjectToDisciplineIncludingDismissal
  deriving Repr, DecidableEq, ToJson

def rightsAtHearing (k : String) : ProcedureRule RightsProceeding RightsInstruction
  | .general here contrary proceeding => do
    if k="7080" then
      return .onlyWhen true .outside (.citation "The Harris-Katz California Taxpayers’ Bill of Rights")
    if k="7081" then
      return .onlyWhen proceeding .outside .correctLiabilityAllowInquiryAndEvidence
    guard (k=="7082")
    return .onlyWhen true .outside (.boardAdministers (here && !contrary))
  | .stay x pending => do
    guard (k=="7083")
    let (required,last,adds) := stayed x
    let position := branch advocate ⟨required,pending⟩
    return .onlyWhen true .outside (.advocateDuties position last adds)
  | .educate x => do
    guard (k=="7084")
    let required := x.newlyRegistered || x.groupInReport || x.auditOrCompliance
    let (means,barredMedia) := branch publicEducation (true,x.electronicBoardMemberOrControllerIdentified)
    return .onlyWhen true .outside (.education required means barredMedia)
  | .annual items => do
    guard (k=="7085")
    return .onlyWhen true .outside (.incompleteInAnnualReview (absentItems items))
  | .plain kind appropriate => do
    guard (k=="7086")
    let (duty,provide) := branch plainLanguage (kind,appropriate)
    return .onlyWhen true .outside (.publishAndExplain duty provide)
  | .evaluation q => do
    guard (k=="7087")
    return .onlyWhen (barred q) (.certifyAnnually false) (.certifyAnnually true)
  | .contacts coordinated evaluates reported => do
    guard (k=="7088")
    return .onlyWhen (coordinated && evaluates && reported) (.employeeReview false) (.employeeReview true)
  | .duration covered elapsed limit => do
    guard (k=="7089")
    return .onlyWhen covered .outside (.cooperativePlan 19890701 (elapsed>limit))
  | .protest x => do
    guard (k=="7090")
    let locationAndAdvice := x.convenientBoardOfficeReasonableTime && x.informedBeforeOfRightToAdvisor
    return ⟨locationAndAdvice,x.recorded,.protestRequirementsMet false,.protestRequirementsMet true,
      .protestRequirementsMet (x.priorNoticeOfRecording && x.taxpayerEntitledToCopy)⟩
  | .conduct q => do
    guard (k=="7092")
    let excluded := q.otherwiseLawfulOrganizedCrimeInquiry ||
      q.multipleViolationInformationExchangeIncludingTax
    return ⟨q.knowingOfficialNontaxInquiryOrSurveillance,excluded,.outside,
      .subjectToDisciplineIncludingDismissal,.outside⟩

theorem no_interest_holiday (x : TraderRights.Stay) (pending : Bool) :
  resolve (rightsAtHearing "7083") (.stay x pending)=some
    (.advocateDuties ⟨true,true,x.irreparableLossSufferedOrImminent,pending,false⟩
      (x.expiryDayBefore+x.pendingStayDaysDuringLimitation) x.penaltiesAndInterestOtherwise) := rfl

theorem hearing_copy_required (told copied : Bool) :
  resolve (rightsAtHearing "7090") (.protest ⟨true,true,true,told,copied⟩)=
    some (.protestRequirementsMet true) ↔ told ∧ copied := by
    cases told <;> cases copied <;> decide +kernel

theorem protected_procedure (k : String) (x : RightsProceeding) (v : RightsInstruction) :
    resolve (rightsAtHearing k) x=some v ↔ permits (rightsAtHearing k) x v :=
  prescribed_effect (rightsAtHearing k) x v
end TaxLaw.ReturnsAndCollectionLaw

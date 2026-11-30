import TaxLaw.CentralRollAndAircraft
import TaxLaw.LocalEqualizationAppeals
import TaxLaw.ReportingAndCorrectingTheRoll
import TaxLaw.StateProcedureStaffingAppealsTexts
namespace TaxLaw.StateProcedureStaffingAppealsLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | staffingAppeals (facts : StaffingAppealsQuestion)
  | appealReferrals (facts : AppealReferralsQuestion)
  | countyProfessionals (facts : CountyProfessionalsQuestion)
  | centralAssessment (facts : CentralAssessmentQuestion)
  | physicalAssetBasis (facts : PhysicalAssetBasisQuestion)
  | allocatedAircraft (facts : AllocatedAircraftQuestion)
  | pastAircraftMarkets (facts : PastAircraftMarketsQuestion)
  | assessorDisclosure (facts : AssessorDisclosureQuestion)
  | localAnnualStatements (facts : LocalAnnualStatementsQuestion)
  | countyAuditSelection (facts : CountyAuditSelectionQuestion)
  | recordingTransfers (facts : RecordingTransfersQuestion)
  | localEscapedProperty (facts : LocalEscapedPropertyQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | staffingAppeals (v : Judgments RegionalEffect)
  | appealReferrals (v : Judgments RegionalEffect)
  | countyProfessionals (v : Judgments RegionalEffect)
  | centralAssessment (v : Judgments RegionalEffect)
  | physicalAssetBasis (v : Judgments RegionalEffect)
  | allocatedAircraft (v : Judgments RegionalEffect)
  | pastAircraftMarkets (v : Judgments RegionalEffect)
  | assessorDisclosure (v : Judgments RegionalEffect)
  | localAnnualStatements (v : Judgments RegionalEffect)
  | countyAuditSelection (v : Judgments AuditResult)
  | recordingTransfers (v : Judgments RegionalEffect)
  | localEscapedProperty (v : Judgments RegionalEffect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .staffingAppeals x => ByText.fromRule .staffingAppeals
      (ReturnsAndCollectionLaw.resolve (staffingAppealsRule c.label) x) _ (staffingAppeals_cases c.label x)
  | .appealReferrals x => ByText.fromRule .appealReferrals
      (ReturnsAndCollectionLaw.resolve (appealReferralsRule c.label) x) _ (appealReferrals_cases c.label x)
  | .countyProfessionals x => ByText.fromRule .countyProfessionals
      (ReturnsAndCollectionLaw.resolve (countyProfessionalsRule c.label) x) _ (countyProfessionals_cases c.label x)
  | .centralAssessment x => ByText.fromRule .centralAssessment
      (ReturnsAndCollectionLaw.resolve (centralAssessmentRule c.label) x) _ (centralAssessment_cases c.label x)
  | .physicalAssetBasis x => ByText.fromRule .physicalAssetBasis
      (ReturnsAndCollectionLaw.resolve (physicalAssetBasisRule c.label) x) _ (physicalAssetBasis_cases c.label x)
  | .allocatedAircraft x => ByText.fromRule .allocatedAircraft
      (ReturnsAndCollectionLaw.resolve (allocatedAircraftRule c.label) x) _ (allocatedAircraft_cases c.label x)
  | .pastAircraftMarkets x => ByText.fromRule .pastAircraftMarkets
      (ReturnsAndCollectionLaw.resolve (pastAircraftMarketsRule c.label) x) _ (pastAircraftMarkets_cases c.label x)
  | .assessorDisclosure x => ByText.fromRule .assessorDisclosure
      (ReturnsAndCollectionLaw.resolve (assessorDisclosureRule c.label) x) _ (assessorDisclosure_cases c.label x)
  | .localAnnualStatements x => ByText.fromRule .localAnnualStatements
      (ReturnsAndCollectionLaw.resolve (localAnnualStatementsRule c.label) x) _ (localAnnualStatements_cases c.label x)
  | .countyAuditSelection x => ByText.fromRule .countyAuditSelection
      (ReturnsAndCollectionLaw.resolve (countyAuditSelectionRule c.label) x) _ (countyAuditSelection_cases c.label x)
  | .recordingTransfers x => ByText.fromRule .recordingTransfers
      (ReturnsAndCollectionLaw.resolve (recordingTransfersRule c.label) x) _ (recordingTransfers_cases c.label x)
  | .localEscapedProperty x => ByText.fromRule .localEscapedProperty
      (ReturnsAndCollectionLaw.resolve (localEscapedPropertyRule c.label) x) _ (localEscapedProperty_cases c.label x)

def library : ByText.Group Code Question Reply := ⟨Code.words,findRule⟩
abbrev Given := ByText.Input Code Question
abbrev Enrolled := library.Entry
abbrev program := library.program
abbrev consequence := library.apply
abbrev Disposition := SourceReading.Decision Reply

theorem on_text {p : Paragraphs.Page} (c : Enrolled p) (g : Option Bool) (q : Question) (v : Reply) :
    consequence ⟨c.rule,g,q⟩ = .effect v ↔
      g = some true ∧ p.body.map Prod.snd = c.rule.words ∧ (findRule c.rule q).permits v :=
  ByText.full_reading library c g q v
end TaxLaw.StateProcedureStaffingAppealsLaw

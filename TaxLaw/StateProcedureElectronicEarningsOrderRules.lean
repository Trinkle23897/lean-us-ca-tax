import TaxLaw.ExciseFilingSources
import TaxLaw.ExciseRemedySources
import TaxLaw.StateProcedureElectronicEarningsOrderTexts
namespace TaxLaw.StateProcedureElectronicEarningsOrderLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | electronicEarningsOrder (facts : ElectronicEarningsOrderQuestion)
  | exciseEmergency (facts : ExciseEmergencyQuestion)
  | improperTransfer (facts : ImproperTransferQuestion)
  | exciseElectronicSignature (facts : ExciseElectronicSignatureQuestion)
  | excisePreparerConduct (facts : ExcisePreparerConductQuestion)
  | exciseCertificate (facts : ExciseCertificateQuestion)
  | exciseDeficiencyService (facts : ExciseDeficiencyServiceQuestion)
  | exciseEstimateNotice (facts : ExciseEstimateNoticeQuestion)
  | exciseAgreement (facts : ExciseAgreementQuestion)
  | exciseRestore (facts : ExciseRestoreQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | electronicEarningsOrder (v : Judgments Effect)
  | exciseEmergency (v : Judgments Effect)
  | improperTransfer (v : Judgments Effect)
  | exciseElectronicSignature (v : Judgments Effect)
  | excisePreparerConduct (v : Judgments Effect)
  | exciseCertificate (v : Judgments Effect)
  | exciseDeficiencyService (v : Judgments Effect)
  | exciseEstimateNotice (v : Judgments Effect)
  | exciseAgreement (v : Judgments Effect)
  | exciseRestore (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .electronicEarningsOrder x => ByText.fromRule .electronicEarningsOrder
      (ReturnsAndCollectionLaw.resolve (electronicEarningsOrderRule c.label) x) _ (electronicEarningsOrder_cases c.label x)
  | .exciseEmergency x => ByText.fromRule .exciseEmergency
      (ReturnsAndCollectionLaw.resolve (exciseEmergencyRule c.label) x) _ (exciseEmergency_cases c.label x)
  | .improperTransfer x => ByText.fromRule .improperTransfer
      (ReturnsAndCollectionLaw.resolve (improperTransferRule c.label) x) _ (improperTransfer_cases c.label x)
  | .exciseElectronicSignature x => ByText.fromRule .exciseElectronicSignature
      (ReturnsAndCollectionLaw.resolve (exciseElectronicSignatureRule c.label) x) _ (exciseElectronicSignature_cases c.label x)
  | .excisePreparerConduct x => ByText.fromRule .excisePreparerConduct
      (ReturnsAndCollectionLaw.resolve (excisePreparerConductRule c.label) x) _ (excisePreparerConduct_cases c.label x)
  | .exciseCertificate x => ByText.fromRule .exciseCertificate
      (ReturnsAndCollectionLaw.resolve (exciseCertificateRule c.label) x) _ (exciseCertificate_cases c.label x)
  | .exciseDeficiencyService x => ByText.fromRule .exciseDeficiencyService
      (ReturnsAndCollectionLaw.resolve (exciseDeficiencyServiceRule c.label) x) _ (exciseDeficiencyService_cases c.label x)
  | .exciseEstimateNotice x => ByText.fromRule .exciseEstimateNotice
      (ReturnsAndCollectionLaw.resolve (exciseEstimateNoticeRule c.label) x) _ (exciseEstimateNotice_cases c.label x)
  | .exciseAgreement x => ByText.fromRule .exciseAgreement
      (ReturnsAndCollectionLaw.resolve (exciseAgreementRule c.label) x) _ (exciseAgreement_cases c.label x)
  | .exciseRestore x => ByText.fromRule .exciseRestore
      (ReturnsAndCollectionLaw.resolve (exciseRestoreRule c.label) x) _ (exciseRestore_cases c.label x)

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
end TaxLaw.StateProcedureElectronicEarningsOrderLaw

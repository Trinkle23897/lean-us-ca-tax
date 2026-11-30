import TaxLaw.RevenueCollectionActions
import TaxLaw.StateProcedureStateJudicialCollectionTexts
namespace TaxLaw.StateProcedureStateJudicialCollectionLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | stateJudicialCollection (facts : StateJudicialCollectionQuestion)
  | prosecuteStateAction (facts : ProsecuteStateActionQuestion)
  | attachmentAndCertificate (facts : AttachmentAndCertificateQuestion)
  | useTaxSummons (facts : UseTaxSummonsQuestion)
  | cumulativeTaxRemedies (facts : CumulativeTaxRemediesQuestion)
  | exciseRegulation (facts : ExciseRegulationQuestion)
  | exciseTaxStaff (facts : ExciseTaxStaffQuestion)
  | stateDebtAgreement (facts : StateDebtAgreementQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | stateJudicialCollection (v : Judgments Effect)
  | prosecuteStateAction (v : Judgments Effect)
  | attachmentAndCertificate (v : Judgments Effect)
  | useTaxSummons (v : Judgments Effect)
  | cumulativeTaxRemedies (v : Judgments Effect)
  | exciseRegulation (v : Judgments Effect)
  | exciseTaxStaff (v : Judgments Effect)
  | stateDebtAgreement (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .stateJudicialCollection x => ByText.fromRule .stateJudicialCollection
      (ReturnsAndCollectionLaw.resolve (stateJudicialCollectionRule c.label) x) _ (stateJudicialCollection_cases c.label x)
  | .prosecuteStateAction x => ByText.fromRule .prosecuteStateAction
      (ReturnsAndCollectionLaw.resolve (prosecuteStateActionRule c.label) x) _ (prosecuteStateAction_cases c.label x)
  | .attachmentAndCertificate x => ByText.fromRule .attachmentAndCertificate
      (ReturnsAndCollectionLaw.resolve (attachmentAndCertificateRule c.label) x) _ (attachmentAndCertificate_cases c.label x)
  | .useTaxSummons x => ByText.fromRule .useTaxSummons
      (ReturnsAndCollectionLaw.resolve (useTaxSummonsRule c.label) x) _ (useTaxSummons_cases c.label x)
  | .cumulativeTaxRemedies x => ByText.fromRule .cumulativeTaxRemedies
      (ReturnsAndCollectionLaw.resolve (cumulativeTaxRemediesRule c.label) x) _ (cumulativeTaxRemedies_cases c.label x)
  | .exciseRegulation x => ByText.fromRule .exciseRegulation
      (ReturnsAndCollectionLaw.resolve (exciseRegulationRule c.label) x) _ (exciseRegulation_cases c.label x)
  | .exciseTaxStaff x => ByText.fromRule .exciseTaxStaff
      (ReturnsAndCollectionLaw.resolve (exciseTaxStaffRule c.label) x) _ (exciseTaxStaff_cases c.label x)
  | .stateDebtAgreement x => ByText.fromRule .stateDebtAgreement
      (ReturnsAndCollectionLaw.resolve (stateDebtAgreementRule c.label) x) _ (stateDebtAgreement_cases c.label x)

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
end TaxLaw.StateProcedureStateJudicialCollectionLaw

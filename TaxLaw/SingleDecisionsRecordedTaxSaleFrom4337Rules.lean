import TaxLaw.RecordedProceeds
import TaxLaw.RecordedProceedsFrom5097_03
import TaxLaw.RecordedTaxSaleFrom4337
import TaxLaw.RecordedTransport
import TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Texts
namespace TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedTaxSaleFrom4337 (facts : RecordedTaxSaleFrom4337Question)
  | recordedProceeds (facts : RecordedProceedsQuestion)
  | recordedProceedsFrom5097_03 (facts : RecordedProceedsFrom5097_03Question)
  | recordedTransport (facts : RecordedTransportQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedTaxSaleFrom4337 (v : Judgments Finding)
  | recordedProceeds (v : Judgments Finding)
  | recordedProceedsFrom5097_03 (v : Judgments Finding)
  | recordedTransport (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedTaxSaleFrom4337 x => ByText.fromRule .recordedTaxSaleFrom4337
      (ReturnsAndCollectionLaw.resolve (recordedTaxSaleFrom4337Rule c.label) x) _ (recordedTaxSaleFrom4337_cases c.label x)
  | .recordedProceeds x => ByText.fromRule .recordedProceeds
      (ReturnsAndCollectionLaw.resolve (recordedProceedsRule c.label) x) _ (recordedProceeds_cases c.label x)
  | .recordedProceedsFrom5097_03 x => ByText.fromRule .recordedProceedsFrom5097_03
      (ReturnsAndCollectionLaw.resolve (recordedProceedsFrom5097_03Rule c.label) x) _ (recordedProceedsFrom5097_03_cases c.label x)
  | .recordedTransport x => ByText.fromRule .recordedTransport
      (ReturnsAndCollectionLaw.resolve (recordedTransportRule c.label) x) _ (recordedTransport_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Law

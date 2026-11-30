import TaxLaw.RecordedEqualization
import TaxLaw.RecordedEqualizationFrom1717
import TaxLaw.RecordedLevy
import TaxLaw.SingleDecisionsRecordedEqualizationTexts
namespace TaxLaw.SingleDecisionsRecordedEqualizationLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedEqualization (facts : RecordedEqualizationQuestion)
  | recordedEqualizationFrom1717 (facts : RecordedEqualizationFrom1717Question)
  | recordedLevy (facts : RecordedLevyQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedEqualization (v : Judgments Finding)
  | recordedEqualizationFrom1717 (v : Judgments Finding)
  | recordedLevy (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedEqualization x => ByText.fromRule .recordedEqualization
      (ReturnsAndCollectionLaw.resolve (recordedEqualizationRule c.label) x) _ (recordedEqualization_cases c.label x)
  | .recordedEqualizationFrom1717 x => ByText.fromRule .recordedEqualizationFrom1717
      (ReturnsAndCollectionLaw.resolve (recordedEqualizationFrom1717Rule c.label) x) _ (recordedEqualizationFrom1717_cases c.label x)
  | .recordedLevy x => ByText.fromRule .recordedLevy
      (ReturnsAndCollectionLaw.resolve (recordedLevyRule c.label) x) _ (recordedLevy_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedEqualizationLaw

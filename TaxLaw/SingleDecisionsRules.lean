import TaxLaw.RecordedValuation
import TaxLaw.RecordedValuationFrom5712
import TaxLaw.RecordedValuationFrom648
import TaxLaw.SingleDecisionsTexts
namespace TaxLaw.SingleDecisionsLaw
open Lean
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedValuation (facts : RecordedValuationQuestion)
  | recordedValuationFrom648 (facts : RecordedValuationFrom648Question)
  | recordedValuationFrom5712 (facts : RecordedValuationFrom5712Question)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedValuation (v : Judgments Finding)
  | recordedValuationFrom648 (v : Judgments Finding)
  | recordedValuationFrom5712 (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedValuation x => ByText.fromRule .recordedValuation
      (ReturnsAndCollectionLaw.resolve (recordedValuationRule c.label) x) _ (recordedValuation_cases c.label x)
  | .recordedValuationFrom648 x => ByText.fromRule .recordedValuationFrom648
      (ReturnsAndCollectionLaw.resolve (recordedValuationFrom648Rule c.label) x) _ (recordedValuationFrom648_cases c.label x)
  | .recordedValuationFrom5712 x => ByText.fromRule .recordedValuationFrom5712
      (ReturnsAndCollectionLaw.resolve (recordedValuationFrom5712Rule c.label) x) _ (recordedValuationFrom5712_cases c.label x)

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
end TaxLaw.SingleDecisionsLaw

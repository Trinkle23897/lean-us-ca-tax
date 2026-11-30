import TaxLaw.RecordedLevyFrom11913
import TaxLaw.RecordedLevyFrom2263_2
import TaxLaw.RecordedPropertyCollection
import TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Texts
namespace TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedLevyFrom2263_2 (facts : RecordedLevyFrom2263_2Question)
  | recordedLevyFrom11913 (facts : RecordedLevyFrom11913Question)
  | recordedPropertyCollection (facts : RecordedPropertyCollectionQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedLevyFrom2263_2 (v : Judgments Finding)
  | recordedLevyFrom11913 (v : Judgments Finding)
  | recordedPropertyCollection (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedLevyFrom2263_2 x => ByText.fromRule .recordedLevyFrom2263_2
      (ReturnsAndCollectionLaw.resolve (recordedLevyFrom2263_2Rule c.label) x) _ (recordedLevyFrom2263_2_cases c.label x)
  | .recordedLevyFrom11913 x => ByText.fromRule .recordedLevyFrom11913
      (ReturnsAndCollectionLaw.resolve (recordedLevyFrom11913Rule c.label) x) _ (recordedLevyFrom11913_cases c.label x)
  | .recordedPropertyCollection x => ByText.fromRule .recordedPropertyCollection
      (ReturnsAndCollectionLaw.resolve (recordedPropertyCollectionRule c.label) x) _ (recordedPropertyCollection_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Law

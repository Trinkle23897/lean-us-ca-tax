import TaxLaw.RecordedPropertyRelief
import TaxLaw.RecordedRoll
import TaxLaw.RecordedRollFrom4839_1
import TaxLaw.RecordedRollFrom743
import TaxLaw.SingleDecisionsRecordedPropertyReliefTexts
namespace TaxLaw.SingleDecisionsRecordedPropertyReliefLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedPropertyRelief (facts : RecordedPropertyReliefQuestion)
  | recordedRoll (facts : RecordedRollQuestion)
  | recordedRollFrom4839_1 (facts : RecordedRollFrom4839_1Question)
  | recordedRollFrom743 (facts : RecordedRollFrom743Question)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedPropertyRelief (v : Judgments Finding)
  | recordedRoll (v : Judgments Finding)
  | recordedRollFrom4839_1 (v : Judgments Finding)
  | recordedRollFrom743 (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedPropertyRelief x => ByText.fromRule .recordedPropertyRelief
      (ReturnsAndCollectionLaw.resolve (recordedPropertyReliefRule c.label) x) _ (recordedPropertyRelief_cases c.label x)
  | .recordedRoll x => ByText.fromRule .recordedRoll
      (ReturnsAndCollectionLaw.resolve (recordedRollRule c.label) x) _ (recordedRoll_cases c.label x)
  | .recordedRollFrom4839_1 x => ByText.fromRule .recordedRollFrom4839_1
      (ReturnsAndCollectionLaw.resolve (recordedRollFrom4839_1Rule c.label) x) _ (recordedRollFrom4839_1_cases c.label x)
  | .recordedRollFrom743 x => ByText.fromRule .recordedRollFrom743
      (ReturnsAndCollectionLaw.resolve (recordedRollFrom743Rule c.label) x) _ (recordedRollFrom743_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedPropertyReliefLaw

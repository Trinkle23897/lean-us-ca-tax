import TaxLaw.RecordedStamped
import TaxLaw.RecordedStampedFrom30442
import TaxLaw.RecordedSurcharges
import TaxLaw.SingleDecisionsRecordedStampedTexts
namespace TaxLaw.SingleDecisionsRecordedStampedLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedStamped (facts : RecordedStampedQuestion)
  | recordedStampedFrom30442 (facts : RecordedStampedFrom30442Question)
  | recordedSurcharges (facts : RecordedSurchargesQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedStamped (v : Judgments Finding)
  | recordedStampedFrom30442 (v : Judgments Finding)
  | recordedSurcharges (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedStamped x => ByText.fromRule .recordedStamped
      (ReturnsAndCollectionLaw.resolve (recordedStampedRule c.label) x) _ (recordedStamped_cases c.label x)
  | .recordedStampedFrom30442 x => ByText.fromRule .recordedStampedFrom30442
      (ReturnsAndCollectionLaw.resolve (recordedStampedFrom30442Rule c.label) x) _ (recordedStampedFrom30442_cases c.label x)
  | .recordedSurcharges x => ByText.fromRule .recordedSurcharges
      (ReturnsAndCollectionLaw.resolve (recordedSurchargesRule c.label) x) _ (recordedSurcharges_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedStampedLaw

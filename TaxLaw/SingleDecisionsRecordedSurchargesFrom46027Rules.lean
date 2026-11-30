import TaxLaw.RecordedExcises
import TaxLaw.RecordedExcisesFrom60360
import TaxLaw.RecordedSurchargesFrom46027
import TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Texts
namespace TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedSurchargesFrom46027 (facts : RecordedSurchargesFrom46027Question)
  | recordedExcises (facts : RecordedExcisesQuestion)
  | recordedExcisesFrom60360 (facts : RecordedExcisesFrom60360Question)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedSurchargesFrom46027 (v : Judgments Finding)
  | recordedExcises (v : Judgments Finding)
  | recordedExcisesFrom60360 (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedSurchargesFrom46027 x => ByText.fromRule .recordedSurchargesFrom46027
      (ReturnsAndCollectionLaw.resolve (recordedSurchargesFrom46027Rule c.label) x) _ (recordedSurchargesFrom46027_cases c.label x)
  | .recordedExcises x => ByText.fromRule .recordedExcises
      (ReturnsAndCollectionLaw.resolve (recordedExcisesRule c.label) x) _ (recordedExcises_cases c.label x)
  | .recordedExcisesFrom60360 x => ByText.fromRule .recordedExcisesFrom60360
      (ReturnsAndCollectionLaw.resolve (recordedExcisesFrom60360Rule c.label) x) _ (recordedExcisesFrom60360_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Law

import TaxLaw.RecordedFuelFrom7318
import TaxLaw.RecordedFuelFrom7493
import TaxLaw.RecordedFuelFrom8603
import TaxLaw.RecordedFuelFrom9432
import TaxLaw.SingleDecisionsRecordedFuelFrom7318Texts
namespace TaxLaw.SingleDecisionsRecordedFuelFrom7318Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedFuelFrom7318 (facts : RecordedFuelFrom7318Question)
  | recordedFuelFrom7493 (facts : RecordedFuelFrom7493Question)
  | recordedFuelFrom8603 (facts : RecordedFuelFrom8603Question)
  | recordedFuelFrom9432 (facts : RecordedFuelFrom9432Question)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedFuelFrom7318 (v : Judgments Finding)
  | recordedFuelFrom7493 (v : Judgments Finding)
  | recordedFuelFrom8603 (v : Judgments Finding)
  | recordedFuelFrom9432 (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedFuelFrom7318 x => ByText.fromRule .recordedFuelFrom7318
      (ReturnsAndCollectionLaw.resolve (recordedFuelFrom7318Rule c.label) x) _ (recordedFuelFrom7318_cases c.label x)
  | .recordedFuelFrom7493 x => ByText.fromRule .recordedFuelFrom7493
      (ReturnsAndCollectionLaw.resolve (recordedFuelFrom7493Rule c.label) x) _ (recordedFuelFrom7493_cases c.label x)
  | .recordedFuelFrom8603 x => ByText.fromRule .recordedFuelFrom8603
      (ReturnsAndCollectionLaw.resolve (recordedFuelFrom8603Rule c.label) x) _ (recordedFuelFrom8603_cases c.label x)
  | .recordedFuelFrom9432 x => ByText.fromRule .recordedFuelFrom9432
      (ReturnsAndCollectionLaw.resolve (recordedFuelFrom9432Rule c.label) x) _ (recordedFuelFrom9432_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedFuelFrom7318Law

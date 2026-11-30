import TaxLaw.RecordedCollection
import TaxLaw.RecordedCollectionFrom8104
import TaxLaw.RecordedProcedure
import TaxLaw.RecordedTrade
import TaxLaw.SingleDecisionsRecordedCollectionTexts
namespace TaxLaw.SingleDecisionsRecordedCollectionLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedCollection (facts : RecordedCollectionQuestion)
  | recordedCollectionFrom8104 (facts : RecordedCollectionFrom8104Question)
  | recordedTrade (facts : RecordedTradeQuestion)
  | recordedProcedure (facts : RecordedProcedureQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedCollection (v : Judgments Finding)
  | recordedCollectionFrom8104 (v : Judgments Finding)
  | recordedTrade (v : Judgments Finding)
  | recordedProcedure (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedCollection x => ByText.fromRule .recordedCollection
      (ReturnsAndCollectionLaw.resolve (recordedCollectionRule c.label) x) _ (recordedCollection_cases c.label x)
  | .recordedCollectionFrom8104 x => ByText.fromRule .recordedCollectionFrom8104
      (ReturnsAndCollectionLaw.resolve (recordedCollectionFrom8104Rule c.label) x) _ (recordedCollectionFrom8104_cases c.label x)
  | .recordedTrade x => ByText.fromRule .recordedTrade
      (ReturnsAndCollectionLaw.resolve (recordedTradeRule c.label) x) _ (recordedTrade_cases c.label x)
  | .recordedProcedure x => ByText.fromRule .recordedProcedure
      (ReturnsAndCollectionLaw.resolve (recordedProcedureRule c.label) x) _ (recordedProcedure_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedCollectionLaw

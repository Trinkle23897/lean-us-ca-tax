import TaxLaw.RecordedFuel
import TaxLaw.RecordedFuelFrom60121
import TaxLaw.RecordedTransportFrom11315
import TaxLaw.RecordedTransportFrom40174
import TaxLaw.SingleDecisionsRecordedTransportFrom11315Texts
namespace TaxLaw.SingleDecisionsRecordedTransportFrom11315Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedTransportFrom11315 (facts : RecordedTransportFrom11315Question)
  | recordedTransportFrom40174 (facts : RecordedTransportFrom40174Question)
  | recordedFuel (facts : RecordedFuelQuestion)
  | recordedFuelFrom60121 (facts : RecordedFuelFrom60121Question)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedTransportFrom11315 (v : Judgments Finding)
  | recordedTransportFrom40174 (v : Judgments Finding)
  | recordedFuel (v : Judgments Finding)
  | recordedFuelFrom60121 (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedTransportFrom11315 x => ByText.fromRule .recordedTransportFrom11315
      (ReturnsAndCollectionLaw.resolve (recordedTransportFrom11315Rule c.label) x) _ (recordedTransportFrom11315_cases c.label x)
  | .recordedTransportFrom40174 x => ByText.fromRule .recordedTransportFrom40174
      (ReturnsAndCollectionLaw.resolve (recordedTransportFrom40174Rule c.label) x) _ (recordedTransportFrom40174_cases c.label x)
  | .recordedFuel x => ByText.fromRule .recordedFuel
      (ReturnsAndCollectionLaw.resolve (recordedFuelRule c.label) x) _ (recordedFuel_cases c.label x)
  | .recordedFuelFrom60121 x => ByText.fromRule .recordedFuelFrom60121
      (ReturnsAndCollectionLaw.resolve (recordedFuelFrom60121Rule c.label) x) _ (recordedFuelFrom60121_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedTransportFrom11315Law

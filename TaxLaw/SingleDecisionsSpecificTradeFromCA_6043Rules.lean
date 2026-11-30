import TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Texts
import TaxLaw.SpecificTradeFromCA_6043
import TaxLaw.SpecificTransport
import TaxLaw.SpecificValuation
import TaxLaw.SpecificValuationFromCA_168_5
namespace TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | specificTradeFromCA_6043 (facts : SpecificTradeFromCA_6043Test)
  | specificTransport (facts : SpecificTransportTest)
  | specificValuation (facts : SpecificValuationTest)
  | specificValuationFromCA_168_5 (facts : SpecificValuationFromCA_168_5Test)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | specificTradeFromCA_6043 (v : Judgments SpecificTradeFromCA_6043Result)
  | specificTransport (v : Judgments SpecificTransportResult)
  | specificValuation (v : Judgments SpecificValuationResult)
  | specificValuationFromCA_168_5 (v : Judgments SpecificValuationFromCA_168_5Result)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .specificTradeFromCA_6043 x => ByText.fromRule .specificTradeFromCA_6043
      (ReturnsAndCollectionLaw.resolve (specificTradeFromCA_6043Rule c.label) x) _ (specificTradeFromCA_6043_cases c.label x)
  | .specificTransport x => ByText.fromRule .specificTransport
      (ReturnsAndCollectionLaw.resolve (specificTransportRule c.label) x) _ (specificTransport_cases c.label x)
  | .specificValuation x => ByText.fromRule .specificValuation
      (ReturnsAndCollectionLaw.resolve (specificValuationRule c.label) x) _ (specificValuation_cases c.label x)
  | .specificValuationFromCA_168_5 x => ByText.fromRule .specificValuationFromCA_168_5
      (ReturnsAndCollectionLaw.resolve (specificValuationFromCA_168_5Rule c.label) x) _ (specificValuationFromCA_168_5_cases c.label x)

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
end TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Law

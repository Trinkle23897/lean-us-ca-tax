import TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Texts
import TaxLaw.SpecificOtherStateFromCA_17954
import TaxLaw.SpecificOtherStateFromCA_6368_5
import TaxLaw.SpecificProcedure
import TaxLaw.SpecificProceeds
import TaxLaw.SpecificPropertyCollection
import TaxLaw.SpecificPropertyRelief
import TaxLaw.SpecificRoll
import TaxLaw.SpecificStamped
import TaxLaw.SpecificSurcharges
import TaxLaw.SpecificTaxSale
import TaxLaw.SpecificTrade
namespace TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | specificOtherStateFromCA_6368_5 (facts : SpecificOtherStateFromCA_6368_5Test)
  | specificOtherStateFromCA_17954 (facts : SpecificOtherStateFromCA_17954Test)
  | specificProcedure (facts : SpecificProcedureTest)
  | specificProceeds (facts : SpecificProceedsTest)
  | specificPropertyCollection (facts : SpecificPropertyCollectionTest)
  | specificPropertyRelief (facts : SpecificPropertyReliefTest)
  | specificRoll (facts : SpecificRollTest)
  | specificStamped (facts : SpecificStampedTest)
  | specificSurcharges (facts : SpecificSurchargesTest)
  | specificTaxSale (facts : SpecificTaxSaleTest)
  | specificTrade (facts : SpecificTradeTest)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | specificOtherStateFromCA_6368_5 (v : Judgments SpecificOtherStateFromCA_6368_5Result)
  | specificOtherStateFromCA_17954 (v : Judgments SpecificOtherStateFromCA_17954Result)
  | specificProcedure (v : Judgments SpecificProcedureResult)
  | specificProceeds (v : Judgments SpecificProceedsResult)
  | specificPropertyCollection (v : Judgments SpecificPropertyCollectionResult)
  | specificPropertyRelief (v : Judgments SpecificPropertyReliefResult)
  | specificRoll (v : Judgments SpecificRollResult)
  | specificStamped (v : Judgments SpecificStampedResult)
  | specificSurcharges (v : Judgments SpecificSurchargesResult)
  | specificTaxSale (v : Judgments SpecificTaxSaleResult)
  | specificTrade (v : Judgments SpecificTradeResult)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .specificOtherStateFromCA_6368_5 x => ByText.fromRule .specificOtherStateFromCA_6368_5
      (ReturnsAndCollectionLaw.resolve (specificOtherStateFromCA_6368_5Rule c.label) x) _ (specificOtherStateFromCA_6368_5_cases c.label x)
  | .specificOtherStateFromCA_17954 x => ByText.fromRule .specificOtherStateFromCA_17954
      (ReturnsAndCollectionLaw.resolve (specificOtherStateFromCA_17954Rule c.label) x) _ (specificOtherStateFromCA_17954_cases c.label x)
  | .specificProcedure x => ByText.fromRule .specificProcedure
      (ReturnsAndCollectionLaw.resolve (specificProcedureRule c.label) x) _ (specificProcedure_cases c.label x)
  | .specificProceeds x => ByText.fromRule .specificProceeds
      (ReturnsAndCollectionLaw.resolve (specificProceedsRule c.label) x) _ (specificProceeds_cases c.label x)
  | .specificPropertyCollection x => ByText.fromRule .specificPropertyCollection
      (ReturnsAndCollectionLaw.resolve (specificPropertyCollectionRule c.label) x) _ (specificPropertyCollection_cases c.label x)
  | .specificPropertyRelief x => ByText.fromRule .specificPropertyRelief
      (ReturnsAndCollectionLaw.resolve (specificPropertyReliefRule c.label) x) _ (specificPropertyRelief_cases c.label x)
  | .specificRoll x => ByText.fromRule .specificRoll
      (ReturnsAndCollectionLaw.resolve (specificRollRule c.label) x) _ (specificRoll_cases c.label x)
  | .specificStamped x => ByText.fromRule .specificStamped
      (ReturnsAndCollectionLaw.resolve (specificStampedRule c.label) x) _ (specificStamped_cases c.label x)
  | .specificSurcharges x => ByText.fromRule .specificSurcharges
      (ReturnsAndCollectionLaw.resolve (specificSurchargesRule c.label) x) _ (specificSurcharges_cases c.label x)
  | .specificTaxSale x => ByText.fromRule .specificTaxSale
      (ReturnsAndCollectionLaw.resolve (specificTaxSaleRule c.label) x) _ (specificTaxSale_cases c.label x)
  | .specificTrade x => ByText.fromRule .specificTrade
      (ReturnsAndCollectionLaw.resolve (specificTradeRule c.label) x) _ (specificTrade_cases c.label x)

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
end TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Law

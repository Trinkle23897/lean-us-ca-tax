import TaxLaw.SingleDecisionsSpecificLevyTexts
import TaxLaw.SpecificLevy
import TaxLaw.SpecificOtherIncome
import TaxLaw.SpecificOtherState
import TaxLaw.SpecificOtherStateFromCA_17031
import TaxLaw.SpecificOtherStateFromCA_24301
namespace TaxLaw.SingleDecisionsSpecificLevyLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | specificLevy (facts : SpecificLevyTest)
  | specificOtherIncome (facts : SpecificOtherIncomeTest)
  | specificOtherState (facts : SpecificOtherStateTest)
  | specificOtherStateFromCA_17031 (facts : SpecificOtherStateFromCA_17031Test)
  | specificOtherStateFromCA_24301 (facts : SpecificOtherStateFromCA_24301Test)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | specificLevy (v : Judgments SpecificLevyResult)
  | specificOtherIncome (v : Judgments SpecificOtherIncomeResult)
  | specificOtherState (v : Judgments SpecificOtherStateResult)
  | specificOtherStateFromCA_17031 (v : Judgments SpecificOtherStateFromCA_17031Result)
  | specificOtherStateFromCA_24301 (v : Judgments SpecificOtherStateFromCA_24301Result)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .specificLevy x => ByText.fromRule .specificLevy
      (ReturnsAndCollectionLaw.resolve (specificLevyRule c.label) x) _ (specificLevy_cases c.label x)
  | .specificOtherIncome x => ByText.fromRule .specificOtherIncome
      (ReturnsAndCollectionLaw.resolve (specificOtherIncomeRule c.label) x) _ (specificOtherIncome_cases c.label x)
  | .specificOtherState x => ByText.fromRule .specificOtherState
      (ReturnsAndCollectionLaw.resolve (specificOtherStateRule c.label) x) _ (specificOtherState_cases c.label x)
  | .specificOtherStateFromCA_17031 x => ByText.fromRule .specificOtherStateFromCA_17031
      (ReturnsAndCollectionLaw.resolve (specificOtherStateFromCA_17031Rule c.label) x) _ (specificOtherStateFromCA_17031_cases c.label x)
  | .specificOtherStateFromCA_24301 x => ByText.fromRule .specificOtherStateFromCA_24301
      (ReturnsAndCollectionLaw.resolve (specificOtherStateFromCA_24301Rule c.label) x) _ (specificOtherStateFromCA_24301_cases c.label x)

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
end TaxLaw.SingleDecisionsSpecificLevyLaw

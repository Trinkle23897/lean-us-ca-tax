import TaxLaw.SingleDecisionsSpecificCollectionTexts
import TaxLaw.SpecificCollection
import TaxLaw.SpecificEqualization
import TaxLaw.SpecificEstate
import TaxLaw.SpecificEstateFromCA_16702
import TaxLaw.SpecificExcises
import TaxLaw.SpecificFuel
import TaxLaw.SpecificIncome
import TaxLaw.SpecificIncomeFromCA_25102
namespace TaxLaw.SingleDecisionsSpecificCollectionLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | specificCollection (facts : SpecificCollectionTest)
  | specificEqualization (facts : SpecificEqualizationTest)
  | specificEstate (facts : SpecificEstateTest)
  | specificEstateFromCA_16702 (facts : SpecificEstateFromCA_16702Test)
  | specificExcises (facts : SpecificExcisesTest)
  | specificFuel (facts : SpecificFuelTest)
  | specificIncome (facts : SpecificIncomeTest)
  | specificIncomeFromCA_25102 (facts : SpecificIncomeFromCA_25102Test)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | specificCollection (v : Judgments SpecificCollectionResult)
  | specificEqualization (v : Judgments SpecificEqualizationResult)
  | specificEstate (v : Judgments SpecificEstateResult)
  | specificEstateFromCA_16702 (v : Judgments SpecificEstateFromCA_16702Result)
  | specificExcises (v : Judgments SpecificExcisesResult)
  | specificFuel (v : Judgments SpecificFuelResult)
  | specificIncome (v : Judgments SpecificIncomeResult)
  | specificIncomeFromCA_25102 (v : Judgments SpecificIncomeFromCA_25102Result)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .specificCollection x => ByText.fromRule .specificCollection
      (ReturnsAndCollectionLaw.resolve (specificCollectionRule c.label) x) _ (specificCollection_cases c.label x)
  | .specificEqualization x => ByText.fromRule .specificEqualization
      (ReturnsAndCollectionLaw.resolve (specificEqualizationRule c.label) x) _ (specificEqualization_cases c.label x)
  | .specificEstate x => ByText.fromRule .specificEstate
      (ReturnsAndCollectionLaw.resolve (specificEstateRule c.label) x) _ (specificEstate_cases c.label x)
  | .specificEstateFromCA_16702 x => ByText.fromRule .specificEstateFromCA_16702
      (ReturnsAndCollectionLaw.resolve (specificEstateFromCA_16702Rule c.label) x) _ (specificEstateFromCA_16702_cases c.label x)
  | .specificExcises x => ByText.fromRule .specificExcises
      (ReturnsAndCollectionLaw.resolve (specificExcisesRule c.label) x) _ (specificExcises_cases c.label x)
  | .specificFuel x => ByText.fromRule .specificFuel
      (ReturnsAndCollectionLaw.resolve (specificFuelRule c.label) x) _ (specificFuel_cases c.label x)
  | .specificIncome x => ByText.fromRule .specificIncome
      (ReturnsAndCollectionLaw.resolve (specificIncomeRule c.label) x) _ (specificIncome_cases c.label x)
  | .specificIncomeFromCA_25102 x => ByText.fromRule .specificIncomeFromCA_25102
      (ReturnsAndCollectionLaw.resolve (specificIncomeFromCA_25102Rule c.label) x) _ (specificIncomeFromCA_25102_cases c.label x)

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
end TaxLaw.SingleDecisionsSpecificCollectionLaw

import TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Texts
import TaxLaw.SpecificIncomeFromCA_195_2
import TaxLaw.SpecificIncomeFromCA_195_96
import TaxLaw.SpecificIncomeFromCA_23736_3
import TaxLaw.SpecificInsurance
import TaxLaw.SpecificInsuranceFromCA_12101
namespace TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | specificIncomeFromCA_23736_3 (facts : SpecificIncomeFromCA_23736_3Test)
  | specificIncomeFromCA_195_2 (facts : SpecificIncomeFromCA_195_2Test)
  | specificIncomeFromCA_195_96 (facts : SpecificIncomeFromCA_195_96Test)
  | specificInsurance (facts : SpecificInsuranceTest)
  | specificInsuranceFromCA_12101 (facts : SpecificInsuranceFromCA_12101Test)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | specificIncomeFromCA_23736_3 (v : Judgments SpecificIncomeFromCA_23736_3Result)
  | specificIncomeFromCA_195_2 (v : Judgments SpecificIncomeFromCA_195_2Result)
  | specificIncomeFromCA_195_96 (v : Judgments SpecificIncomeFromCA_195_96Result)
  | specificInsurance (v : Judgments SpecificInsuranceResult)
  | specificInsuranceFromCA_12101 (v : Judgments SpecificInsuranceFromCA_12101Result)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .specificIncomeFromCA_23736_3 x => ByText.fromRule .specificIncomeFromCA_23736_3
      (ReturnsAndCollectionLaw.resolve (specificIncomeFromCA_23736_3Rule c.label) x) _ (specificIncomeFromCA_23736_3_cases c.label x)
  | .specificIncomeFromCA_195_2 x => ByText.fromRule .specificIncomeFromCA_195_2
      (ReturnsAndCollectionLaw.resolve (specificIncomeFromCA_195_2Rule c.label) x) _ (specificIncomeFromCA_195_2_cases c.label x)
  | .specificIncomeFromCA_195_96 x => ByText.fromRule .specificIncomeFromCA_195_96
      (ReturnsAndCollectionLaw.resolve (specificIncomeFromCA_195_96Rule c.label) x) _ (specificIncomeFromCA_195_96_cases c.label x)
  | .specificInsurance x => ByText.fromRule .specificInsurance
      (ReturnsAndCollectionLaw.resolve (specificInsuranceRule c.label) x) _ (specificInsurance_cases c.label x)
  | .specificInsuranceFromCA_12101 x => ByText.fromRule .specificInsuranceFromCA_12101
      (ReturnsAndCollectionLaw.resolve (specificInsuranceFromCA_12101Rule c.label) x) _ (specificInsuranceFromCA_12101_cases c.label x)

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
end TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Law

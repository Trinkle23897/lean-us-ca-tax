import TaxLaw.EnactDrinkTaxes
import TaxLaw.EnactDueProcess
import TaxLaw.EnactElections
import TaxLaw.EnactEnvironmental
import TaxLaw.EnactEnvironmentalFromCA_45001
import TaxLaw.EnactEscapeRoll
import TaxLaw.EnactExamination
import TaxLaw.EnactExciseAssessment
import TaxLaw.SectionDecisionsEnactDrinkTaxesTexts
namespace TaxLaw.SectionDecisionsEnactDrinkTaxesLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactDrinkTaxes (facts : EnactDrinkTaxesInput)
  | enactDueProcess (facts : EnactDueProcessInput)
  | enactElections (facts : EnactElectionsInput)
  | enactEnvironmental (facts : EnactEnvironmentalInput)
  | enactEnvironmentalFromCA_45001 (facts : EnactEnvironmentalFromCA_45001Input)
  | enactEscapeRoll (facts : EnactEscapeRollInput)
  | enactExamination (facts : EnactExaminationInput)
  | enactExciseAssessment (facts : EnactExciseAssessmentInput)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactDrinkTaxes (v : Judgments EnactDrinkTaxesValue)
  | enactDueProcess (v : Judgments EnactDueProcessValue)
  | enactElections (v : Judgments EnactElectionsValue)
  | enactEnvironmental (v : Judgments EnactEnvironmentalValue)
  | enactEnvironmentalFromCA_45001 (v : Judgments EnactEnvironmentalFromCA_45001Value)
  | enactEscapeRoll (v : Judgments EnactEscapeRollValue)
  | enactExamination (v : Judgments EnactExaminationValue)
  | enactExciseAssessment (v : Judgments EnactExciseAssessmentValue)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactDrinkTaxes x => ByText.fromRule .enactDrinkTaxes
      (ReturnsAndCollectionLaw.resolve (enactDrinkTaxesRule c.label) x) _ (enactDrinkTaxes_cases c.label x)
  | .enactDueProcess x => ByText.fromRule .enactDueProcess
      (ReturnsAndCollectionLaw.resolve (enactDueProcessRule c.label) x) _ (enactDueProcess_cases c.label x)
  | .enactElections x => ByText.fromRule .enactElections
      (ReturnsAndCollectionLaw.resolve (enactElectionsRule c.label) x) _ (enactElections_cases c.label x)
  | .enactEnvironmental x => ByText.fromRule .enactEnvironmental
      (ReturnsAndCollectionLaw.resolve (enactEnvironmentalRule c.label) x) _ (enactEnvironmental_cases c.label x)
  | .enactEnvironmentalFromCA_45001 x => ByText.fromRule .enactEnvironmentalFromCA_45001
      (ReturnsAndCollectionLaw.resolve (enactEnvironmentalFromCA_45001Rule c.label) x) _ (enactEnvironmentalFromCA_45001_cases c.label x)
  | .enactEscapeRoll x => ByText.fromRule .enactEscapeRoll
      (ReturnsAndCollectionLaw.resolve (enactEscapeRollRule c.label) x) _ (enactEscapeRoll_cases c.label x)
  | .enactExamination x => ByText.fromRule .enactExamination
      (ReturnsAndCollectionLaw.resolve (enactExaminationRule c.label) x) _ (enactExamination_cases c.label x)
  | .enactExciseAssessment x => ByText.fromRule .enactExciseAssessment
      (ReturnsAndCollectionLaw.resolve (enactExciseAssessmentRule c.label) x) _ (enactExciseAssessment_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactDrinkTaxesLaw

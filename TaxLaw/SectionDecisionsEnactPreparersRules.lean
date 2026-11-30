import TaxLaw.EnactPreparers
import TaxLaw.EnactProcedure
import TaxLaw.EnactProcedureFromCA_43057
import TaxLaw.EnactProcedureFromCA_61001
import TaxLaw.EnactProcedureFromCA_6935
import TaxLaw.SectionDecisionsEnactPreparersTexts
namespace TaxLaw.SectionDecisionsEnactPreparersLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactPreparers (facts : EnactPreparersInput)
  | enactProcedure (facts : EnactProcedureInput)
  | enactProcedureFromCA_43057 (facts : EnactProcedureFromCA_43057Input)
  | enactProcedureFromCA_61001 (facts : EnactProcedureFromCA_61001Input)
  | enactProcedureFromCA_6935 (facts : EnactProcedureFromCA_6935Input)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactPreparers (v : Judgments EnactPreparersValue)
  | enactProcedure (v : Judgments EnactProcedureValue)
  | enactProcedureFromCA_43057 (v : Judgments EnactProcedureFromCA_43057Value)
  | enactProcedureFromCA_61001 (v : Judgments EnactProcedureFromCA_61001Value)
  | enactProcedureFromCA_6935 (v : Judgments EnactProcedureFromCA_6935Value)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactPreparers x => ByText.fromRule .enactPreparers
      (ReturnsAndCollectionLaw.resolve (enactPreparersRule c.label) x) _ (enactPreparers_cases c.label x)
  | .enactProcedure x => ByText.fromRule .enactProcedure
      (ReturnsAndCollectionLaw.resolve (enactProcedureRule c.label) x) _ (enactProcedure_cases c.label x)
  | .enactProcedureFromCA_43057 x => ByText.fromRule .enactProcedureFromCA_43057
      (ReturnsAndCollectionLaw.resolve (enactProcedureFromCA_43057Rule c.label) x) _ (enactProcedureFromCA_43057_cases c.label x)
  | .enactProcedureFromCA_61001 x => ByText.fromRule .enactProcedureFromCA_61001
      (ReturnsAndCollectionLaw.resolve (enactProcedureFromCA_61001Rule c.label) x) _ (enactProcedureFromCA_61001_cases c.label x)
  | .enactProcedureFromCA_6935 x => ByText.fromRule .enactProcedureFromCA_6935
      (ReturnsAndCollectionLaw.resolve (enactProcedureFromCA_6935Rule c.label) x) _ (enactProcedureFromCA_6935_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactPreparersLaw

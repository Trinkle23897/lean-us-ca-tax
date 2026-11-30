import TaxLaw.LocalReferenceSubjects
import TaxLaw.SingleDecisionsExactPolicyTexts
namespace TaxLaw.SingleDecisionsExactPolicyLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | exactPolicy (facts : LocalPolicy)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | exactPolicy (v : Judgments LocalResult)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .exactPolicy x => ByText.fromRule .exactPolicy
      (ReturnsAndCollectionLaw.resolve (exactPolicyRule c.label) x) _ (exactPolicy_cases c.label x)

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
end TaxLaw.SingleDecisionsExactPolicyLaw

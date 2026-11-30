import TaxLaw.LevyAllocation
import TaxLaw.RealtyCollectionsTexts
namespace TaxLaw.RealtyCollectionsLaw
open Lean
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | securedDues (facts : DueQuestion)
  | propertyDelinquency (facts : DelinquencyQuestion)
  | levyAllocation (facts : LevyQuestion)
  | securedOwner (facts : SecuredOwner)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | securedDues (v : Judgments Effect)
  | propertyDelinquency (v : Judgments Effect)
  | levyAllocation (v : Judgments Effect)
  | securedOwner (v : SecuredOwnerBill)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .securedDues x => ByText.fromRule .securedDues
      (ReturnsAndCollectionLaw.resolve (securedDuesRule c.label) x) _ (securedDues_cases c.label x)
  | .propertyDelinquency x => ByText.fromRule .propertyDelinquency
      (ReturnsAndCollectionLaw.resolve (propertyDelinquencyRule c.label) x) _ (propertyDelinquency_cases c.label x)
  | .levyAllocation x => ByText.fromRule .levyAllocation
      (ReturnsAndCollectionLaw.resolve (levyAllocationRule c.label) x) _ (levyAllocation_cases c.label x)
  | .securedOwner x => ByText.fromRule .securedOwner
      (ReturnsAndCollectionLaw.resolve (securedOwnerRule c.label) x) _ (securedOwner_cases c.label x)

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
end TaxLaw.RealtyCollectionsLaw

import TaxLaw.DependentDecisions
namespace TaxLaw.ParentLaw
open Lean
def IncomeRules (x : FamilyYear) (b : Bool) (s : Statement) :=
  let a := s.assessedTax.us
  let t := s.assessedTax.ca
  let f := s.filing
  let gross := income x b
  let items := ordinaryItems f gross
  let standard := standardInput f
  Gives .beforeBenefit (.assistance (planAt x b)) (.assistance (s.excludedAssistance,s.taxedAssistance)) ∧
  Gives .stateExcluded (.assistance (planAt x b)) (.assistance (s.excludedAssistance,s.taxedAssistance)) ∧
  Gives .federalGross (.receipts (statute61 x b)) (.receipts gross) ∧
  Gives .stateGross (.receipts (statute61 x b)) (.receipts gross) ∧
  Gives .federalNet (.adjusted ⟨gross,[],true⟩) (.adjusted a.agi) ∧
  Gives .stateNet (.adjusted ⟨gross,[],true⟩) (.adjusted t.agi) ∧
  Gives .federalTaxable (.standard standard) (.standard a.deduction) ∧
  Gives .stateStandard (.standard standard) (.standard t.deduction) ∧
  Gives .federalTaxable (.base items) (.base (a.agi-a.deduction)) ∧
  Gives .stateTaxable (.base items) (.base (t.agi-t.deduction)) ∧
  a.taxable = max 0 (a.agi-a.deduction) ∧ t.taxable = max 0 (t.agi-t.deduction)
theorem amounts_on_forms (x : FamilyYear) (b : Bool) :
   IncomeRules x b (forSide x b) := by
  let f := fileAs x.family b
  have task := (assistance_plus_interest x b).1
  have k (ca : Bool) : withAdjustments ca ⟨income x b,[],true⟩ = some (income x b : Int) := by
    simp [withAdjustments]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try rw [entered]
  · rfl
  · rfl
  · exact liftRule Reply.receipts task
  · exact liftRule Reply.receipts task
  · exact liftRule Reply.adjusted (k false)
  · exact liftRule Reply.adjusted (k true)
  · exact liftRule Reply.standard (congrArg some (adult_allowance false f))
  · exact liftRule Reply.standard (congrArg some (adult_allowance true f))
  · exact liftRule Reply.base (congrArg some (taxable_ordinary false f _))
  · exact liftRule Reply.base (congrArg some (taxable_ordinary true f _))
  · dsimp only [forSide,assessed,payFederal,billedTax]; omega
  · dsimp only [forSide,assessed,payState,billedTax]; omega
end TaxLaw.ParentLaw

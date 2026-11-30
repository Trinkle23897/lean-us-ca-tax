import TaxLaw.DeductionOfInterest

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InterestDeductionClausesFacts where
  | secUS_163 (facts : CharacterOfInterest)
  deriving Repr, ToJson, FromJson

def yearlyInterestPlan : InterestDeductionClausesFacts → Plan Effect
  | .secUS_163 x => ⟨"US:163",debtClauses163 x⟩

def yearlyInterestRule := readPlan yearlyInterestPlan
theorem yearlyInterest_cases (k : String) (x : InterestDeductionClausesFacts) (v : Judgments Effect) :
    resolve (yearlyInterestRule k) x = some v ↔ permits (yearlyInterestRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

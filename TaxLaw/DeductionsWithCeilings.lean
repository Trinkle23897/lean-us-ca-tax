import TaxLaw.CharitableFloorsAndHighBrackets

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive HighBracketsClaim where
  | secUS_68 (facts : NetItemization)
  deriving Repr, ToJson, FromJson

def overallClaimPlan : HighBracketsClaim → Plan Effect
  | .secUS_68 x => ⟨"US:68",finalItemization x⟩

def itemizerCapRule := readPlan overallClaimPlan
theorem itemizerCap_cases (k : String) (x : HighBracketsClaim) (v : Judgments Effect) :
    resolve (itemizerCapRule k) x = some v ↔ permits (itemizerCapRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

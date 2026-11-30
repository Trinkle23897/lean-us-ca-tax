import TaxLaw.MatchingConnectedPayments

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RestrictionsOnDeductionsFacts where
  | secUS_265 (facts : ExemptFinancing)
  | secUS_267 (facts : Matching267)
  deriving Repr, ToJson, FromJson

def deductionLinksPlan : RestrictionsOnDeductionsFacts → Plan Effect
  | .secUS_265 x => ⟨"US:265",expense265 x⟩
  | .secUS_267 x => ⟨"US:267",Matching267.lines x⟩

def deductionLinksRule := readPlan deductionLinksPlan
theorem deductionLinks_cases (k : String) (x : RestrictionsOnDeductionsFacts) (v : Judgments Effect) :
    resolve (deductionLinksRule k) x = some v ↔ permits (deductionLinksRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

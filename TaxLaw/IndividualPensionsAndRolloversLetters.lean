import TaxLaw.ConversionInBothPensionLedgers

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IndividualPensionsAndRolloversQuery where
  | code408 (x : AnnualIRAFacts)
  | code408A (x : RothTaxYear)
  deriving Repr, FromJson, ToJson

def individualPensionsAndRolloversPlan : IndividualPensionsAndRolloversQuery → Plan Effect
  | .code408 x => ⟨"US:408",iraAccountRows x⟩
  | .code408A x => ⟨"US:408A",rothAccountRows x⟩

abbrev individualPensionsAndRolloversRule := readPlan individualPensionsAndRolloversPlan
theorem individualPensionsAndRollovers_cases (k : String) (q : IndividualPensionsAndRolloversQuery) (v : Judgments Effect) :
    resolve (individualPensionsAndRolloversRule k) q = some v ↔ permits (individualPensionsAndRolloversRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

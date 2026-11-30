import TaxLaw.ForeignOilTaxReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SeparateCreditIssues where
  | ordinary904 (x : CreditLimitationFacts)
  | oil907 (x : OilYear)
  deriving Repr, FromJson, ToJson

def foreignCeilingsPlan : SeparateCreditIssues → Plan Effect
  | .ordinary904 x => ⟨"US:904",limitationRows x⟩
  | .oil907 x => ⟨"US:907",oilLimitationRows x⟩

abbrev foreignCeilingsRule := readPlan foreignCeilingsPlan
theorem foreignCeilings_cases (k : String) (q : SeparateCreditIssues) (v : Judgments Effect) :
    resolve (foreignCeilingsRule k) q = some v ↔ permits (foreignCeilingsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

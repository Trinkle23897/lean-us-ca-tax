import TaxLaw.ForeignServiceDetails

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ForeignPayIssues where
  | services911 (x : EarnedAbroad)
  | foreign912 (x : CivilianAssistance)
  deriving Repr, FromJson, ToJson

def earningsAbroadPlan : ForeignPayIssues → Plan Effect
  | .services911 x => ⟨"US:911",servicesAbroadRows x⟩
  | .foreign912 x => ⟨"US:912",allowance912Rows x⟩

abbrev earningsAbroadRule := readPlan earningsAbroadPlan
theorem earningsAbroad_cases (k : String) (q : ForeignPayIssues) (v : Judgments Effect) :
    resolve (earningsAbroadRule k) q = some v ↔ permits (earningsAbroadRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

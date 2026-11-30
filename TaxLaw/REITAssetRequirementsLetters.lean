import TaxLaw.TrustForeclosureAndOwners

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive REITAssetRequirementsQuery where
  | code856 (x : TrustConditions)
  deriving Repr, FromJson, ToJson

def realtyEligibilityYearPlan : REITAssetRequirementsQuery → Plan Effect
  | .code856 x => ⟨"US:856",reitQualificationRules x⟩

abbrev realtyEligibilityYearRule := readPlan realtyEligibilityYearPlan
theorem realtyEligibilityYear_cases (k : String) (q : REITAssetRequirementsQuery) (v : Judgments Effect) :
    resolve (realtyEligibilityYearRule k) q = some v ↔ permits (realtyEligibilityYearRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

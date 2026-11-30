import TaxLaw.CertifiedBenefitRestrictions

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive UnderfundedPlanRestrictionsQuery where
  | code418E (x : InsolventPayouts)
  | code436 (x : RestrictionsOnBenefits)
  deriving Repr, FromJson, ToJson

def insufficientPensionAssetsPlan : UnderfundedPlanRestrictionsQuery → Plan Effect
  | .code418E x => ⟨"US:418E",resourceForecastRows x⟩
  | .code436 x => ⟨"US:436",fundingRestrictionRows x⟩

abbrev insufficientPensionAssetsRule := readPlan insufficientPensionAssetsPlan
theorem insufficientPensionAssets_cases (k : String) (q : UnderfundedPlanRestrictionsQuery) (v : Judgments Effect) :
    resolve (insufficientPensionAssetsRule k) q = some v ↔ permits (insufficientPensionAssetsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

import TaxLaw.AggregatedBenefitsAndCreditLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IndexedPensionAmountsQuery where
  | code415 (x : AggregatedPlanLimits)
  deriving Repr, FromJson, ToJson

def maximumCombinedBenefitsPlan : IndexedPensionAmountsQuery → Plan Effect
  | .code415 x => ⟨"US:415",allAggregatedPlanLimits x⟩

abbrev maximumCombinedBenefitsRule := readPlan maximumCombinedBenefitsPlan
theorem maximumCombinedBenefits_cases (k : String) (q : IndexedPensionAmountsQuery) (v : Judgments Effect) :
    resolve (maximumCombinedBenefitsRule k) q = some v ↔ permits (maximumCombinedBenefitsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

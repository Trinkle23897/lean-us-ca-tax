import TaxLaw.RealtyLossWaterfall

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OrderedBusinessLossQuery where
  | code461 (x : ExpensePeriod)
  | code465 (x : LossAtRisk)
  | code469 (x : ActivityLimit)
  deriving Repr, FromJson, ToJson

def postRiskLossOrdersPlan : OrderedBusinessLossQuery → Plan Effect
  | .code461 x => ⟨"US:461",expenseTimingRules x⟩
  | .code465 x => ⟨"US:465",activityRiskDetails x⟩
  | .code469 x => ⟨"US:469",passiveAllowanceRules x⟩

abbrev postRiskLossOrdersRule := readPlan postRiskLossOrdersPlan
theorem postRiskLossOrders_cases (k : String) (q : OrderedBusinessLossQuery) (v : Judgments Effect) :
    resolve (postRiskLossOrdersRule k) q = some v ↔ permits (postRiskLossOrdersRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

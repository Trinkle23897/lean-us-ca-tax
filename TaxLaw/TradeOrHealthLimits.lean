import TaxLaw.TradeLimitsOnOutlays

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TradeOrHealthLimitsFacts where
  | secUS_162 (facts : OutlayLimits)
  | secUS_213 (facts : ItemizedHealth213)
  deriving Repr, ToJson, FromJson

def deductionsByOutlayPlan : TradeOrHealthLimitsFacts → Plan Effect
  | .secUS_162 x => ⟨"US:162",tradeCosts x⟩
  | .secUS_213 x => ⟨"US:213",medicalExpenseRows x⟩

def deductionsByOutlayRule := readPlan deductionsByOutlayPlan
theorem deductionsByOutlay_cases (k : String) (x : TradeOrHealthLimitsFacts) (v : Judgments Effect) :
    resolve (deductionsByOutlayRule k) x = some v ↔ permits (deductionsByOutlayRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

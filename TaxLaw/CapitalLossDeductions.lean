import TaxLaw.YearsForCapitalLoss

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CapitalLossDeductionsFacts where
  | secUS_1211 (facts : TaxableSales)
  | secUS_1212 (facts : YearForLoss)
  | secUS_1221 (facts : AssetOnSale)
  | secUS_1222 (facts : TaxableSales)
  | secUS_1223 (facts : PeriodOnSale)
  deriving Repr, ToJson, FromJson

def lossThroughYearsPlan : CapitalLossDeductionsFacts → Plan Effect
  | .secUS_1211 x => ⟨"US:1211",TaxableSales.limitRows x⟩
  | .secUS_1212 x => ⟨"US:1212",YearForLoss.lines x⟩
  | .secUS_1221 x => ⟨"US:1221",AssetOnSale.lines x⟩
  | .secUS_1222 x => ⟨"US:1222",TaxableSales.lines x⟩
  | .secUS_1223 x => ⟨"US:1223",PeriodOnSale.lines x⟩

def lossThroughYearsRule := readPlan lossThroughYearsPlan
theorem lossThroughYears_cases (k : String) (x : CapitalLossDeductionsFacts) (v : Judgments Effect) :
    resolve (lossThroughYearsRule k) x = some v ↔ permits (lossThroughYearsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

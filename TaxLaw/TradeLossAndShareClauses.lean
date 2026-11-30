import TaxLaw.PassThroughAndActiveMinimum

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TradeLossAndShareClausesFacts where
  | secUS_172 (facts : NetLossFacts)
  | secUS_199A (facts : Business199)
  deriving Repr, ToJson, FromJson

def netOperatingByYearPlan : TradeLossAndShareClausesFacts → Plan Effect
  | .secUS_172 x => ⟨"US:172",rows172 x⟩
  | .secUS_199A x => ⟨"US:199A",rows199 x⟩

def netOperatingByYearRule := readPlan netOperatingByYearPlan
theorem netOperatingByYear_cases (k : String) (x : TradeLossAndShareClausesFacts) (v : Judgments Effect) :
    resolve (netOperatingByYearRule k) x = some v ↔ permits (netOperatingByYearRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

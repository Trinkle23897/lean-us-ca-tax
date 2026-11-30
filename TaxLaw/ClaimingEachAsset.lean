import TaxLaw.ExpensingUnderBothCodes

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DepreciationClaim where
  | sec17250 (facts : ExpenseLaw.Point168 × Machine.Vines × ExpenseLaw.Treatment)
  | sec17250_5 (facts : Machine.ForecastSection)
  | sec17255 (facts : Election179)
  | secUS_169 (facts : AirAndWater)
  | secUS_179 (facts : Election179)
  deriving Repr, ToJson, FromJson

def assetYearPlan : DepreciationClaim → Plan Effect
  | .sec17250 x => ⟨"17250",localAcceleratedYears x⟩
  | .sec17250_5 x => ⟨"17250.5",forecastSections x⟩
  | .sec17255 x => ⟨"17255",state179 x⟩
  | .secUS_169 x => ⟨"US:169",environmentalRule x⟩
  | .secUS_179 x => ⟨"US:179",allExpensing179 x⟩

def basisRecoveryYearsRule := readPlan assetYearPlan
theorem basisRecoveryYears_cases (k : String) (x : DepreciationClaim) (v : Judgments Effect) :
    resolve (basisRecoveryYearsRule k) x = some v ↔ permits (basisRecoveryYearsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

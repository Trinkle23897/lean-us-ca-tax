import TaxLaw.StateShareAfterMoving

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DeductibleInPeriod where
  | sec17276_21 (facts : CarryLaw.PauseYear)
  | sec17276_23 (facts : CarryLaw.PauseYear)
  | sec17276_24 (facts : CarryLaw.PauseYear)
  | sec17280 (facts : ExemptDebtCost)
  | sec17301_3 (facts : ExchangeGainLaw.Periods)
  | sec17302 (facts : MovedSupport)
  | sec17307 (facts : Sourced.RetirementCost × ExchangeGainLaw.Periods × ExchangeGainLaw.Periods)
  deriving Repr, ToJson, FromJson

def allocateByPeriod : DeductibleInPeriod → Plan Effect
  | .sec17276_21 x => ⟨"17276.21",throughRecession x⟩
  | .sec17276_23 x => ⟨"17276.23",throughPandemic x⟩
  | .sec17276_24 x => ⟨"17276.24",throughBudget x⟩
  | .sec17280 x => ⟨"17280",california265 x⟩
  | .sec17301_3 x => ⟨"17301.3",stateIncomeAreas x⟩
  | .sec17302 x => ⟨"17302",proratedSupport x⟩
  | .sec17307 x => ⟨"17307",stateRetirementBase x⟩

def incomeAcrossPeriodsRule := readPlan allocateByPeriod
theorem incomeAcrossPeriods_cases (k : String) (x : DeductibleInPeriod) (v : Judgments Effect) :
    resolve (incomeAcrossPeriodsRule k) x = some v ↔ permits (incomeAcrossPeriodsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

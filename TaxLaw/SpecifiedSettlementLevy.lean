import TaxLaw.SettlementFundAddOn

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SpecifiedSettlementLevyFacts where
  | secCA_22000_RTC22000_20262329 (facts : SettlementBeneficiary)
  deriving Repr, ToJson, FromJson

def fundSurchargePlan : SpecifiedSettlementLevyFacts → Plan Effect
  | .secCA_22000_RTC22000_20262329 x => ⟨"CA:22000@RTC22000.20262329",SettlementBeneficiary.rows x⟩

def fundSurchargeRule := readPlan fundSurchargePlan
theorem fundSurcharge_cases (k : String) (x : SpecifiedSettlementLevyFacts) (v : Judgments Effect) :
    resolve (fundSurchargeRule k) x = some v ↔ permits (fundSurchargeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

import TaxLaw.CountyRebateEnforcement

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive UniformLocalTaxFacts where
  | secCA_7202_RTC7202_200324_16 (facts : UniformLevyEvent)
  | secCA_7203_1_RTC7203_1_200461010 (facts : UniformLevyEvent)
  | secCA_7203_RTC7203_200324_18 (facts : UniformLevyEvent)
  | secCA_7205_1_RTC7205_1_200277542 (facts : VehicleLeaseAddress)
  | secCA_7204_03_RTC7204_03_20053911 (facts : Local.Airport)
  | secCA_7213_RTC7213_20248421 (facts : RebateNotice)
  deriving Repr, ToJson, FromJson

def uniformBillsPlan : UniformLocalTaxFacts → Plan Effect
  | .secCA_7202_RTC7202_200324_16 x => ⟨"CA:7202@RTC7202.200324.16",UniformLevyEvent.sales x⟩
  | .secCA_7203_1_RTC7203_1_200461010 x => ⟨"CA:7203.1@RTC7203.1.200461010",UniformLevyEvent.transfer x⟩
  | .secCA_7203_RTC7203_200324_18 x => ⟨"CA:7203@RTC7203.200324.18",UniformLevyEvent.uses x⟩
  | .secCA_7205_1_RTC7205_1_200277542 x => ⟨"CA:7205.1@RTC7205.1.200277542",VehicleLeaseAddress.rows x⟩
  | .secCA_7204_03_RTC7204_03_20053911 x => ⟨"CA:7204.03@RTC7204.03.20053911",terminalLines x⟩
  | .secCA_7213_RTC7213_20248421 x => ⟨"CA:7213@RTC7213.20248421",RebateNotice.lines x⟩

def uniformBillsRule := readPlan uniformBillsPlan
theorem uniformBills_cases (k : String) (x : UniformLocalTaxFacts) (v : Judgments Effect) :
    resolve (uniformBillsRule k) x = some v ↔ permits (uniformBillsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

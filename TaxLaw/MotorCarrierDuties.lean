import TaxLaw.PropertyCarriers

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MotorCarrierDutiesFacts where
  | secCA_7231_RTC7231_19976526 (facts : TransportPermit)
  | secCA_7232_RTC7232_2007661 (facts : TransportPermit)
  | secCA_7234_RTC7234_1996104248 (facts : TransportPermit)
  | secCA_7235_RTC7235_20135002 (facts : TransportPermit)
  | secCA_7236_RTC7236_20135004 (facts : TransportPermit)
  deriving Repr, ToJson, FromJson

def haulingPlan : MotorCarrierDutiesFacts → Plan Effect
  | .secCA_7231_RTC7231_19976526 x => ⟨"CA:7231@RTC7231.19976526",TransportPermit.title x⟩
  | .secCA_7232_RTC7232_2007661 x => ⟨"CA:7232@RTC7232.2007661",TransportPermit.classes x⟩
  | .secCA_7234_RTC7234_1996104248 x => ⟨"CA:7234@RTC7234.1996104248",TransportPermit.substitutes x⟩
  | .secCA_7235_RTC7235_20135002 x => ⟨"CA:7235@RTC7235.20135002",TransportPermit.safetyFees x⟩
  | .secCA_7236_RTC7236_20135004 x => ⟨"CA:7236@RTC7236.20135004",TransportPermit.feesDue x⟩

def haulingRule := readPlan haulingPlan
theorem hauling_cases (k : String) (x : MotorCarrierDutiesFacts) (v : Judgments Effect) :
    resolve (haulingRule k) x = some v ↔ permits (haulingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

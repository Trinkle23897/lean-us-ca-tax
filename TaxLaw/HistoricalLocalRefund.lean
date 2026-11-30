import TaxLaw.AerospaceTransmittals

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive HistoricalLocalRefundFacts where
  | secCA_7204_2_RTC7204_2_19928025 (facts : FederalContractClaim)
  deriving Repr, ToJson, FromJson

def aerospaceAwardsPlan : HistoricalLocalRefundFacts → Plan Effect
  | .secCA_7204_2_RTC7204_2_19928025 x => ⟨"CA:7204.2@RTC7204.2.19928025",FederalContractClaim.rows x⟩

def aerospaceAwardsRule := readPlan aerospaceAwardsPlan
theorem aerospaceAwards_cases (k : String) (x : HistoricalLocalRefundFacts) (v : Judgments Effect) :
    resolve (aerospaceAwardsRule k) x = some v ↔ permits (aerospaceAwardsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

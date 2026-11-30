import TaxLaw.GainThroughControlledStock

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DepreciationAcrossSalesFacts where
  | secUS_1245 (facts : Recovery1245)
  | secUS_1248 (facts : StockAbroad)
  | secUS_1250 (facts : RealRecovery)
  | secUS_1252 (facts : ExtractionLoss)
  | secUS_1254 (facts : ExtractionLoss)
  | secUS_1255 (facts : ExtractionLoss)
  | secUS_1257 (facts : ExtractionLoss)
  deriving Repr, ToJson, FromJson

def costPreviouslyOrdinaryPlan : DepreciationAcrossSalesFacts → Plan Effect
  | .secUS_1245 x => ⟨"US:1245",Recovery1245.lines x⟩
  | .secUS_1248 x => ⟨"US:1248",StockAbroad.lines x⟩
  | .secUS_1250 x => ⟨"US:1250",RealRecovery.lines x⟩
  | .secUS_1252 x => ⟨"US:1252",ExtractionLoss.landRows x⟩
  | .secUS_1254 x => ⟨"US:1254",ExtractionLoss.mineralRows x⟩
  | .secUS_1255 x => ⟨"US:1255",ExtractionLoss.costRows x⟩
  | .secUS_1257 x => ⟨"US:1257",ExtractionLoss.wetRows x⟩

def costPreviouslyOrdinaryRule := readPlan costPreviouslyOrdinaryPlan
theorem costPreviouslyOrdinary_cases (k : String) (x : DepreciationAcrossSalesFacts) (v : Judgments Effect) :
    resolve (costPreviouslyOrdinaryRule k) x = some v ↔ permits (costPreviouslyOrdinaryRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

import TaxLaw.DispositionWithHistory

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PropertyBasisToSaleFacts where
  | secUS_1001 (facts : SaleHistory)
  | secUS_1011 (facts : SaleHistory)
  | secUS_1012 (facts : SaleHistory)
  | secUS_1014 (facts : DeathBasis)
  | secUS_1015 (facts : TransferredGift)
  | secUS_1016 (facts : AdjustmentLot)
  | secUS_1017 (facts : DebtAdjustment)
  | secUS_1023 (facts : Bool)
  | secUS_1040 (facts : Disposition.Farm)
  | secUS_1041 (facts : Disposition.Spousal)
  deriving Repr, ToJson, FromJson

def successiveBasisPlan : PropertyBasisToSaleFacts → Plan Effect
  | .secUS_1001 x => ⟨"US:1001",SaleHistory.rows1001 x⟩
  | .secUS_1011 x => ⟨"US:1011",SaleHistory.rows1011 x⟩
  | .secUS_1012 x => ⟨"US:1012",SaleHistory.rows1012 x⟩
  | .secUS_1014 x => ⟨"US:1014",DeathBasis.lines x⟩
  | .secUS_1015 x => ⟨"US:1015",TransferredGift.lines x⟩
  | .secUS_1016 x => ⟨"US:1016",AdjustmentLot.lines x⟩
  | .secUS_1017 x => ⟨"US:1017",DebtAdjustment.lines x⟩
  | .secUS_1023 x => ⟨"US:1023",directions1023 x⟩
  | .secUS_1040 x => ⟨"US:1040",inheritedFarm x⟩
  | .secUS_1041 x => ⟨"US:1041",formerSpouses x⟩

def successiveBasisRule := readPlan successiveBasisPlan
theorem successiveBasis_cases (k : String) (x : PropertyBasisToSaleFacts) (v : Judgments Effect) :
    resolve (successiveBasisRule k) x = some v ↔ permits (successiveBasisRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

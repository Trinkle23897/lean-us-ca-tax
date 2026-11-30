import TaxLaw.ServiceTransferAndPrivateShares

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TaxOnReceipts where
  | secUS_73 (facts : ReceiptsLaw.Performer)
  | secUS_74 (facts : AwardCalculation)
  | secUS_75 (facts : MunicipalInventory)
  | secUS_77 (facts : Listed.Method × Nat)
  | secUS_80 (facts : Listed.Restored)
  | secUS_83 (facts : ServiceLedger83)
  | secUS_85 (facts : Benefits.Jobless)
  | secUS_87 (facts : Listed.Fuel)
  | secUS_90 (facts : Listed.Water)
  | secUS_91 (facts : Listed.ForeignBranch)
  deriving Repr, ToJson, FromJson

def taxableTransfersPlan : TaxOnReceipts → Plan Effect
  | .secUS_73 x => ⟨"US:73",childService73 x⟩
  | .secUS_74 x => ⟨"US:74",achievements74 x⟩
  | .secUS_75 x => ⟨"US:75",premiumRows75 x⟩
  | .secUS_77 x => ⟨"US:77",farmerRows77 x⟩
  | .secUS_80 x => ⟨"US:80",restorationRows80 x⟩
  | .secUS_83 x => ⟨"US:83",plans83 x⟩
  | .secUS_85 x => ⟨"US:85",benefitRows85 x⟩
  | .secUS_87 x => ⟨"US:87",fuelRows87 x⟩
  | .secUS_90 x => ⟨"US:90",irrigationRows90 x⟩
  | .secUS_91 x => ⟨"US:91",branchRows91 x⟩

def taxableTransfersRule := readPlan taxableTransfersPlan
theorem taxableTransfers_cases (k : String) (x : TaxOnReceipts) (v : Judgments Effect) :
    resolve (taxableTransfersRule k) x = some v ↔ permits (taxableTransfersRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

import TaxLaw.ForeignEstateReturn

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AbroadEstateAccountsFacts where
  | secUS_2101 (facts : ForeignEstateReturn)
  | secUS_2102 (facts : ForeignEstateReturn)
  | secUS_2104 (facts : BorderAsset)
  | secUS_2105 (facts : BorderAsset)
  | secUS_2106 (facts : ForeignEstateReturn)
  | secUS_2107 (facts : ForeignEstateReturn)
  | secUS_2108 (facts : PresidentialAction)
  deriving Repr, ToJson, FromJson

def decedentSitusPlan : AbroadEstateAccountsFacts → Plan Effect
  | .secUS_2101 x => ⟨"US:2101",ForeignEstateReturn.imposed x⟩
  | .secUS_2102 x => ⟨"US:2102",ForeignEstateReturn.credits x⟩
  | .secUS_2104 x => ⟨"US:2104",BorderAsset.rows x⟩
  | .secUS_2105 x => ⟨"US:2105",BorderAsset.exceptions x⟩
  | .secUS_2106 x => ⟨"US:2106",ForeignEstateReturn.offsets x⟩
  | .secUS_2107 x => ⟨"US:2107",ForeignEstateReturn.exitRows x⟩
  | .secUS_2108 x => ⟨"US:2108",PresidentialAction.rows x⟩

def decedentSitusRule := readPlan decedentSitusPlan
theorem decedentSitus_cases (k : String) (x : AbroadEstateAccountsFacts) (v : Judgments Effect) :
    resolve (decedentSitusRule k) x = some v ↔ permits (decedentSitusRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

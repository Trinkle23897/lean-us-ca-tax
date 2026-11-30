import TaxLaw.BusinessDispositionPool

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DispositionAssetCharacterFacts where
  | secUS_1231 (facts : Balance1231)
  | secUS_1235 (facts : AssetCharacterLaw.Patent)
  | secUS_1236 (facts : AssetCharacterLaw.Dealer)
  | secUS_1237 (facts : LotToSell)
  | secUS_1239 (facts : Markets.Transfer × Int)
  | secUS_1242 (facts : SmallStock)
  | secUS_1243 (facts : SmallStock)
  | secUS_1244 (facts : SmallStock)
  | secUS_1249 (facts : AssetCharacterLaw.AlienFirm)
  | secUS_1253 (facts : Markets.License)
  deriving Repr, ToJson, FromJson

def propertyOfBusinessPlan : DispositionAssetCharacterFacts → Plan Effect
  | .secUS_1231 x => ⟨"US:1231",Balance1231.lines x⟩
  | .secUS_1235 x => ⟨"US:1235",patentAssignment x⟩
  | .secUS_1236 x => ⟨"US:1236",investmentDealer x⟩
  | .secUS_1237 x => ⟨"US:1237",LotToSell.lines x⟩
  | .secUS_1239 x => ⟨"US:1239",familyAssetSold x⟩
  | .secUS_1242 x => ⟨"US:1242",SmallStock.sbic false x⟩
  | .secUS_1243 x => ⟨"US:1243",SmallStock.sbic true x⟩
  | .secUS_1244 x => ⟨"US:1244",SmallStock.lines x⟩
  | .secUS_1249 x => ⟨"US:1249",outboundIntangibles x⟩
  | .secUS_1253 x => ⟨"US:1253",retainedRights x⟩

def propertyOfBusinessRule := readPlan propertyOfBusinessPlan
theorem propertyOfBusiness_cases (k : String) (x : DispositionAssetCharacterFacts) (v : Judgments Effect) :
    resolve (propertyOfBusinessRule k) x = some v ↔ permits (propertyOfBusinessRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

import TaxLaw.ShareOfAffordableHousing

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AffordableHousingAward where
  | tax23610z5y20269314 (x : OwnerCreditYear)
  | tax23610z5y5 (x : OwnerCreditYear)
  | tax17058y20269313 (x : OwnerCreditYear)
  | tax17058y5 (x : OwnerCreditYear)
  deriving Repr, FromJson, ToJson

def basisAndHousingSalesPlan : AffordableHousingAward → Plan Effect
  | .tax23610z5y20269314 x => ⟨"23610.5@RTC23610.5.20269314",affordableHousingPlanRows false true x⟩
  | .tax23610z5y5 x => ⟨"23610.5@RTC23610.5.20269314.5",affordableHousingPlanRows true true x⟩
  | .tax17058y20269313 x => ⟨"17058@RTC17058.20269313",affordableHousingPlanRows false false x⟩
  | .tax17058y5 x => ⟨"17058@RTC17058.20269313.5",affordableHousingPlanRows true false x⟩

abbrev basisAndHousingSalesRule := readPlan basisAndHousingSalesPlan
theorem basisAndHousingSales_cases (k : String) (q : AffordableHousingAward) (v : Judgments Effect) :
    resolve (basisAndHousingSalesRule k) q = some v ↔ permits (basisAndHousingSalesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

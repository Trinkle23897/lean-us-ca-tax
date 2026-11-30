import TaxLaw.RelationsBetweenStockGrants

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PostGrantRightsQuery where
  | code421 (x : PathFromGrant)
  | code422 (x : RestrictedOptionUse)
  | code423 (x : EmployeeStock.Lot)
  | code424 (x : EmployeeOptionHistory)
  deriving Repr, FromJson, ToJson

def statutoryEmployeeStockPlan : PostGrantRightsQuery → Plan Effect
  | .code421 x => ⟨"US:421",transferOfOptionRows x⟩
  | .code422 x => ⟨"US:422",incentiveGrantRows x⟩
  | .code423 x => ⟨"US:423",purchasedEmployeeLotRows x⟩
  | .code424 x => ⟨"US:424",changeOfStockOptionRows x⟩

abbrev statutoryEmployeeStockRule := readPlan statutoryEmployeeStockPlan
theorem statutoryEmployeeStock_cases (k : String) (q : PostGrantRightsQuery) (v : Judgments Effect) :
    resolve (statutoryEmployeeStockRule k) q = some v ↔ permits (statutoryEmployeeStockRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

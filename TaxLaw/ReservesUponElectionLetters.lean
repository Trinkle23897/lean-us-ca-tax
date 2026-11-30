import TaxLaw.ThreeElectedFundRegimes

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ReservesUponElectionQuery where
  | code468 (x : ReserveSite)
  | code468A (x : PlantFund)
  | code468B (x : TortSettlement)
  deriving Repr, FromJson, ToJson

def taxesOnElectedFundsPlan : ReservesUponElectionQuery → Plan Effect
  | .code468 x => ⟨"US:468",reserveForSite x⟩
  | .code468A x => ⟨"US:468A",decommissionFund x⟩
  | .code468B x => ⟨"US:468B",designatedSettlement x⟩

abbrev taxesOnElectedFundsRule := readPlan taxesOnElectedFundsPlan
theorem taxesOnElectedFunds_cases (k : String) (q : ReservesUponElectionQuery) (v : Judgments Effect) :
    resolve (taxesOnElectedFundsRule k) q = some v ↔ permits (taxesOnElectedFundsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

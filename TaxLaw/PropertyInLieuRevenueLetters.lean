import TaxLaw.VehicleFeeExchange
import TaxLaw.SalesRecoveryAndPledges

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PropertyInLieuRevenueQuery where
  | tax97z68 (x : SalesCompensation)
  | tax97z69 (x : ProtectedSchoolPledge)
  | tax97z70 (x : VehicleSubstitution)
  deriving Repr, FromJson, ToJson

def exchangesSalesVehiclePlan : PropertyInLieuRevenueQuery → Plan Effect
  | .tax97z68 x => ⟨"97.68",exchangeAtSalesSunset x⟩
  | .tax97z69 x => ⟨"97.69",pledgedSchoolReplacement x⟩
  | .tax97z70 x => ⟨"97.70",vehicleComputation x⟩

abbrev exchangesSalesVehicleRule := readPlan exchangesSalesVehiclePlan
theorem exchangesSalesVehicle_cases (k : String) (q : PropertyInLieuRevenueQuery) (v : Judgments Effect) :
    resolve (exchangesSalesVehicleRule k) q = some v ↔ permits (exchangesSalesVehicleRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

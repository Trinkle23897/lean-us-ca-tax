import TaxLaw.DistrictRestitution
namespace TaxLaw.DistrictCases
open Lean

inductive Task where
  | burnsTax (facts : Local.Burns)
  | splitJet (facts : Local.Airport)
  | vehicleRental (facts : Local.VehicleUse)
  | localOffset (facts : Local.Deduction)
  | localContract (facts : Local.Start)
  | twoDistricts (facts : Local.RetailCase)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | burnsTax (r : Local.Split)
  | splitJet (r : Local.Distribution)
  | vehicleRental (r : Local.OriginalSitus)
  | localOffset (r : Local.Offset)
  | localContract (r : Option TaxLaw.Date)
  | twoDistricts (r : Local.TaxDue)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .burnsTax q => toJson q
    | .splitJet q => toJson q
    | .vehicleRental q => toJson q
    | .localOffset q => toJson q
    | .localContract q => toJson q
    | .twoDistricts q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .burnsTax x => return .burnsTax (← Local.localBill x)
  | .splitJet x => return .splitJet (← Local.shares x)
  | .vehicleRental x => return .vehicleRental (← Local.leaseCity x)
  | .localOffset x => return .localOffset (← Local.deferRefund x)
  | .localContract x => return .localContract (← Local.earliest25 x)
  | .twoDistricts x => return .twoDistricts (← Local.retail x)
end TaxLaw.DistrictCases

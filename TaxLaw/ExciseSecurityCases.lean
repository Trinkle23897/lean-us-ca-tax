import TaxLaw.SecurityRelease
namespace TaxLaw.ExciseSecurityCases
open Lean

inductive Task where
  | vehicleRank (facts : ExciseSecurity.FuelVehicle)
  | lienRegister (facts : ExciseSecurity.EntryDates)
  | bankHold (facts : ExciseSecurity.BankDeposit)
  | fundResale (facts : ExciseSecurity.Invoice)
  | acquirer (facts : ExciseSecurity.Acquirer)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | vehicleRank (r : ExciseSecurity.VehicleLien)
  | lienRegister (r : ExciseSecurity.RealWindow)
  | bankHold (r : ExciseSecurity.BankLimits)
  | fundResale (r : ExciseSecurity.Split)
  | acquirer (r : Merchants.Clearance)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .vehicleRank q => toJson q
    | .lienRegister q => toJson q
    | .bankHold q => toJson q
    | .fundResale q => toJson q
    | .acquirer q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .vehicleRank x => return .vehicleRank (← ExciseSecurity.confirmDiesel x)
  | .lienRegister x => return .lienRegister (← ExciseSecurity.expiryDate x)
  | .bankHold x => return .bankHold (ExciseSecurity.freezeCompare x)
  | .fundResale x => return .fundResale (ExciseSecurity.resale x)
  | .acquirer x => return .acquirer (← ExciseSecurity.compareRisk x)
end TaxLaw.ExciseSecurityCases

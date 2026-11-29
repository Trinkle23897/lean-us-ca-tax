import TaxLaw.MotorAllocations
namespace TaxLaw.LicenseFeesCases
open Lean

inductive Task where
  | registrationSALT (facts : LicenseFees.Registration)
  | veteransVLF (facts : LicenseFees.Veteran)
  | lostVlf (facts : LicenseFees.Lost)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | registrationSALT (r : LicenseFees.Taxes)
  | veteransVLF (r : LicenseFees.LicenseRelief)
  | lostVlf (r : LicenseFees.Recovery)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .registrationSALT q => toJson q
    | .veteransVLF q => toJson q
    | .lostVlf q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .registrationSALT x => return .registrationSALT (← LicenseFees.registration x)
  | .veteransVLF x => return .veteransVLF (← LicenseFees.classify x)
  | .lostVlf x => return .lostVlf (LicenseFees.lostBill x)
end TaxLaw.LicenseFeesCases

import TaxLaw.ExemptAcquisition
namespace TaxLaw.RollRepairCases
open Lean

inductive Task where
  | cancelFine (facts : RollRepair.LocalEvent)
  | olderRatio (facts : RollRepair.Increased)
  | wrongLot (facts : RollRepair.Wrong)
  | publicTaking (facts : RollRepair.Take)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | cancelFine (r : RollRepair.Resolution)
  | olderRatio (r : RollRepair.Increase)
  | wrongLot (r : RollRepair.Reapplied)
  | publicTaking (r : RollRepair.Split)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .cancelFine q => toJson q
    | .olderRatio q => toJson q
    | .wrongLot q => toJson q
    | .publicTaking q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .cancelFine x => return .cancelFine (← RollRepair.relief x)
  | .olderRatio x => return .olderRatio (← RollRepair.corrected x)
  | .wrongLot x => return .wrongLot (← RollRepair.reapply x)
  | .publicTaking x => return .publicTaking (← RollRepair.acquired x)
end TaxLaw.RollRepairCases

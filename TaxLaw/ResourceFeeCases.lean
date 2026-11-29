import TaxLaw.TankMaintenance
namespace TaxLaw.ResourceFeeCases
open Lean

inductive Task where
  | lithiumLadder (facts : ResourceFee.Extraction)
  | caOilSpill (facts : ResourceFee.Receipt)
  | caTank (facts : ResourceFee.Tank)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | lithiumLadder (r : ResourceFee.Levy)
  | caOilSpill (r : ResourceFee.Spill)
  | caTank (r : ResourceFee.Maintenance)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .lithiumLadder q => toJson q
    | .caOilSpill q => toJson q
    | .caTank q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .lithiumLadder x => return .lithiumLadder (← ResourceFee.operation x)
  | .caOilSpill x => return .caOilSpill (← ResourceFee.combined x)
  | .caTank x => return .caTank (← ResourceFee.storage x)
end TaxLaw.ResourceFeeCases

import TaxLaw.PhysicalMaterials
namespace TaxLaw.AssetSitusCases
open Lean

inductive Task where
  | airport (facts : AssetSitus.Airport)
  | fractionAir (facts : AssetSitus.Fleet)
  | waterSitus (facts : AssetSitus.Transport)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | airport (r : AssetSitus.Allocated)
  | fractionAir (r : AssetSitus.Assessment)
  | waterSitus (r : AssetSitus.Counties)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .airport q => toJson q
    | .fractionAir q => toJson q
    | .waterSitus q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .airport x => return .airport (← AssetSitus.annualFlight x)
  | .fractionAir x => return .fractionAir (← AssetSitus.fractional x)
  | .waterSitus x => return .waterSitus (AssetSitus.ports x)
end TaxLaw.AssetSitusCases

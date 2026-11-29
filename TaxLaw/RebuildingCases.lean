import TaxLaw.PriorResidence
namespace TaxLaw.RebuildingCases
open Lean

inductive Task where
  | insuranceHouse (facts : Rebuilding.Family)
  | pooledPolicy (facts : Rebuilding.Policy)
  | monthlySale (facts : Rebuilding.History)
  | buyControl (facts : Rebuilding.Land)
  | farmDeadline (facts : Rebuilding.Herd)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | insuranceHouse (r : Rebuilding.Filed)
  | pooledPolicy (r : Rebuilding.Statement)
  | monthlySale (r : Rebuilding.HouseReturn)
  | buyControl (r : Rebuilding.LandTax)
  | farmDeadline (r : Rebuilding.DairyResult)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .insuranceHouse q => toJson q
    | .pooledPolicy q => toJson q
    | .monthlySale q => toJson q
    | .buyControl q => toJson q
    | .farmDeadline q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .insuranceHouse x => return .insuranceHouse (← Rebuilding.combine x)
  | .pooledPolicy x => return .pooledPolicy (← Rebuilding.insurance x)
  | .monthlySale x => return .monthlySale (← Rebuilding.saleFromHistory x)
  | .buyControl x => return .buyControl (← Rebuilding.fileLand x)
  | .farmDeadline x => return .farmDeadline (← Rebuilding.affected x)
end TaxLaw.RebuildingCases

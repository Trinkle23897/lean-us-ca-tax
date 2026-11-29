import TaxLaw.EnergyAccounts
namespace TaxLaw.UtilitiesCases
open Lean

inductive Task where
  | timberLow (facts : Utilities.Quarter)
  | energyRuling (facts : Utilities.Electric)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | timberLow (r : Utilities.Yield)
  | energyRuling (r : Utilities.Current)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .timberLow q => toJson q
    | .energyRuling q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .timberLow x => return .timberLow (← Utilities.yieldReport x)
  | .energyRuling x => return .energyRuling (← Utilities.electricity x)
end TaxLaw.UtilitiesCases

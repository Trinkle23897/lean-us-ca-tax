import TaxLaw.StateProcedureDealerAndFuelAdvancesExamples
namespace TaxLaw.StateProcedureDealerAndFuelAdvancesLawCases
open Lean

inductive Task where
  | textStateProcedureDealerAndFuelAdvances (facts : StateProcedureDealerAndFuelAdvancesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureDealerAndFuelAdvances (r : StateProcedureDealerAndFuelAdvancesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureDealerAndFuelAdvances q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureDealerAndFuelAdvances x => return .textStateProcedureDealerAndFuelAdvances (StateProcedureDealerAndFuelAdvancesLaw.consequence x)
end TaxLaw.StateProcedureDealerAndFuelAdvancesLawCases

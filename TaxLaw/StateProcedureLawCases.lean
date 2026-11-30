import TaxLaw.StateProcedureExamples
namespace TaxLaw.StateProcedureLawCases
open Lean

inductive Task where
  | textStateProcedure (facts : StateProcedureLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedure (r : StateProcedureLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedure q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedure x => return .textStateProcedure (StateProcedureLaw.consequence x)
end TaxLaw.StateProcedureLawCases

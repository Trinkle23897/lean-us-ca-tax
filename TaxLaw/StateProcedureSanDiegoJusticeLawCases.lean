import TaxLaw.StateProcedureSanDiegoJusticeExamples
namespace TaxLaw.StateProcedureSanDiegoJusticeLawCases
open Lean

inductive Task where
  | textStateProcedureSanDiegoJustice (facts : StateProcedureSanDiegoJusticeLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureSanDiegoJustice (r : StateProcedureSanDiegoJusticeLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureSanDiegoJustice q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureSanDiegoJustice x => return .textStateProcedureSanDiegoJustice (StateProcedureSanDiegoJusticeLaw.consequence x)
end TaxLaw.StateProcedureSanDiegoJusticeLawCases

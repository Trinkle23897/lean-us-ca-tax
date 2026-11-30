import TaxLaw.StateProcedureFuelLienPriorityExamples
namespace TaxLaw.StateProcedureFuelLienPriorityLawCases
open Lean

inductive Task where
  | textStateProcedureFuelLienPriority (facts : StateProcedureFuelLienPriorityLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureFuelLienPriority (r : StateProcedureFuelLienPriorityLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureFuelLienPriority q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureFuelLienPriority x => return .textStateProcedureFuelLienPriority (StateProcedureFuelLienPriorityLaw.consequence x)
end TaxLaw.StateProcedureFuelLienPriorityLawCases

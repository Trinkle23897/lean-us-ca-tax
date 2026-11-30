import TaxLaw.StateProcedureCompletingLocalRollExamples
namespace TaxLaw.StateProcedureCompletingLocalRollLawCases
open Lean

inductive Task where
  | textStateProcedureCompletingLocalRoll (facts : StateProcedureCompletingLocalRollLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureCompletingLocalRoll (r : StateProcedureCompletingLocalRollLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureCompletingLocalRoll q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureCompletingLocalRoll x => return .textStateProcedureCompletingLocalRoll (StateProcedureCompletingLocalRollLaw.consequence x)
end TaxLaw.StateProcedureCompletingLocalRollLawCases

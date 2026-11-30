import TaxLaw.StateProcedureIncomeCreditInterestExamples
namespace TaxLaw.StateProcedureIncomeCreditInterestLawCases
open Lean

inductive Task where
  | textStateProcedureIncomeCreditInterest (facts : StateProcedureIncomeCreditInterestLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureIncomeCreditInterest (r : StateProcedureIncomeCreditInterestLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureIncomeCreditInterest q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureIncomeCreditInterest x => return .textStateProcedureIncomeCreditInterest (StateProcedureIncomeCreditInterestLaw.consequence x)
end TaxLaw.StateProcedureIncomeCreditInterestLawCases

import TaxLaw.StateProcedureRegionalRecordAccessExamples
namespace TaxLaw.StateProcedureRegionalRecordAccessLawCases
open Lean

inductive Task where
  | textStateProcedureRegionalRecordAccess (facts : StateProcedureRegionalRecordAccessLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureRegionalRecordAccess (r : StateProcedureRegionalRecordAccessLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureRegionalRecordAccess q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureRegionalRecordAccess x => return .textStateProcedureRegionalRecordAccess (StateProcedureRegionalRecordAccessLaw.consequence x)
end TaxLaw.StateProcedureRegionalRecordAccessLawCases

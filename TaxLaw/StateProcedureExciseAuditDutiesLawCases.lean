import TaxLaw.StateProcedureExciseAuditDutiesExamples
namespace TaxLaw.StateProcedureExciseAuditDutiesLawCases
open Lean

inductive Task where
  | textStateProcedureExciseAuditDuties (facts : StateProcedureExciseAuditDutiesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureExciseAuditDuties (r : StateProcedureExciseAuditDutiesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureExciseAuditDuties q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureExciseAuditDuties x => return .textStateProcedureExciseAuditDuties (StateProcedureExciseAuditDutiesLaw.consequence x)
end TaxLaw.StateProcedureExciseAuditDutiesLawCases

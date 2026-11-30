import TaxLaw.StateProcedureStaffingAppealsExamples
namespace TaxLaw.StateProcedureStaffingAppealsLawCases
open Lean

inductive Task where
  | textStateProcedureStaffingAppeals (facts : StateProcedureStaffingAppealsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureStaffingAppeals (r : StateProcedureStaffingAppealsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureStaffingAppeals q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureStaffingAppeals x => return .textStateProcedureStaffingAppeals (StateProcedureStaffingAppealsLaw.consequence x)
end TaxLaw.StateProcedureStaffingAppealsLawCases

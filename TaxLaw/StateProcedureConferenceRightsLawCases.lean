import TaxLaw.StateProcedureConferenceRightsExamples
namespace TaxLaw.StateProcedureConferenceRightsLawCases
open Lean

inductive Task where
  | textStateProcedureConferenceRights (facts : StateProcedureConferenceRightsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureConferenceRights (r : StateProcedureConferenceRightsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureConferenceRights q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureConferenceRights x => return .textStateProcedureConferenceRights (StateProcedureConferenceRightsLaw.consequence x)
end TaxLaw.StateProcedureConferenceRightsLawCases

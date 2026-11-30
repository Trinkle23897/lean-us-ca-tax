import TaxLaw.StateProcedureUrgentHearingExamples
namespace TaxLaw.StateProcedureUrgentHearingLawCases
open Lean

inductive Task where
  | textStateProcedureUrgentHearing (facts : StateProcedureUrgentHearingLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureUrgentHearing (r : StateProcedureUrgentHearingLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureUrgentHearing q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureUrgentHearing x => return .textStateProcedureUrgentHearing (StateProcedureUrgentHearingLaw.consequence x)
end TaxLaw.StateProcedureUrgentHearingLawCases

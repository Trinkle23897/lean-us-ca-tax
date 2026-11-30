import TaxLaw.StateProcedureInsolvencyPreferenceExamples
namespace TaxLaw.StateProcedureInsolvencyPreferenceLawCases
open Lean

inductive Task where
  | textStateProcedureInsolvencyPreference (facts : StateProcedureInsolvencyPreferenceLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureInsolvencyPreference (r : StateProcedureInsolvencyPreferenceLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureInsolvencyPreference q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureInsolvencyPreference x => return .textStateProcedureInsolvencyPreference (StateProcedureInsolvencyPreferenceLaw.consequence x)
end TaxLaw.StateProcedureInsolvencyPreferenceLawCases

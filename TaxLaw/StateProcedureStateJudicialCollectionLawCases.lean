import TaxLaw.StateProcedureStateJudicialCollectionExamples
namespace TaxLaw.StateProcedureStateJudicialCollectionLawCases
open Lean

inductive Task where
  | textStateProcedureStateJudicialCollection (facts : StateProcedureStateJudicialCollectionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureStateJudicialCollection (r : StateProcedureStateJudicialCollectionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureStateJudicialCollection q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureStateJudicialCollection x => return .textStateProcedureStateJudicialCollection (StateProcedureStateJudicialCollectionLaw.consequence x)
end TaxLaw.StateProcedureStateJudicialCollectionLawCases

import TaxLaw.StateProcedureRetailActRemediesExamples
namespace TaxLaw.StateProcedureRetailActRemediesLawCases
open Lean

inductive Task where
  | textStateProcedureRetailActRemedies (facts : StateProcedureRetailActRemediesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureRetailActRemedies (r : StateProcedureRetailActRemediesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureRetailActRemedies q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureRetailActRemedies x => return .textStateProcedureRetailActRemedies (StateProcedureRetailActRemediesLaw.consequence x)
end TaxLaw.StateProcedureRetailActRemediesLawCases

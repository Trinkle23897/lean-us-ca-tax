import TaxLaw.StateProcedureAdjustedRetailBasesExamples
namespace TaxLaw.StateProcedureAdjustedRetailBasesLawCases
open Lean

inductive Task where
  | textStateProcedureAdjustedRetailBases (facts : StateProcedureAdjustedRetailBasesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureAdjustedRetailBases (r : StateProcedureAdjustedRetailBasesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureAdjustedRetailBases q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureAdjustedRetailBases x => return .textStateProcedureAdjustedRetailBases (StateProcedureAdjustedRetailBasesLaw.consequence x)
end TaxLaw.StateProcedureAdjustedRetailBasesLawCases

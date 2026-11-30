import TaxLaw.LocalConstructionCoverage
namespace TaxLaw.CodeConstructionLawCases
open Lean

inductive Task where
  | textCodeConstruction (facts : CodeConstructionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCodeConstruction (r : CodeConstructionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCodeConstruction q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCodeConstruction x => return .textCodeConstruction (CodeConstructionLaw.consequence x)
end TaxLaw.CodeConstructionLawCases

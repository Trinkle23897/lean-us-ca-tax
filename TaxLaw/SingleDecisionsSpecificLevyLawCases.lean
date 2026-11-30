import TaxLaw.SingleDecisionsSpecificLevyExamples
namespace TaxLaw.SingleDecisionsSpecificLevyLawCases
open Lean

inductive Task where
  | textSingleDecisionsSpecificLevy (facts : SingleDecisionsSpecificLevyLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsSpecificLevy (r : SingleDecisionsSpecificLevyLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsSpecificLevy q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsSpecificLevy x => return .textSingleDecisionsSpecificLevy (SingleDecisionsSpecificLevyLaw.consequence x)
end TaxLaw.SingleDecisionsSpecificLevyLawCases

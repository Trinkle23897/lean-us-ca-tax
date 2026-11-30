import TaxLaw.SingleDecisionsSpecificCollectionExamples
namespace TaxLaw.SingleDecisionsSpecificCollectionLawCases
open Lean

inductive Task where
  | textSingleDecisionsSpecificCollection (facts : SingleDecisionsSpecificCollectionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsSpecificCollection (r : SingleDecisionsSpecificCollectionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsSpecificCollection q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsSpecificCollection x => return .textSingleDecisionsSpecificCollection (SingleDecisionsSpecificCollectionLaw.consequence x)
end TaxLaw.SingleDecisionsSpecificCollectionLawCases

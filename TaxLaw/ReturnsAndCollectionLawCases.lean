import TaxLaw.LocalReturnCoverage
namespace TaxLaw.ReturnsAndCollectionLawCases
open Lean

inductive Task where
  | textReturnsAndCollection (facts : ReturnsAndCollectionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textReturnsAndCollection (r : ReturnsAndCollectionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textReturnsAndCollection q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textReturnsAndCollection x => return .textReturnsAndCollection (ReturnsAndCollectionLaw.consequence x)
end TaxLaw.ReturnsAndCollectionLawCases

import TaxLaw.RealtyCollectionsExamples
namespace TaxLaw.RealtyCollectionsLawCases
open Lean

inductive Task where
  | textRealtyCollections (facts : RealtyCollectionsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textRealtyCollections (r : RealtyCollectionsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textRealtyCollections q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textRealtyCollections x => return .textRealtyCollections (RealtyCollectionsLaw.consequence x)
end TaxLaw.RealtyCollectionsLawCases

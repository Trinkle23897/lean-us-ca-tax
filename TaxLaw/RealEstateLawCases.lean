import TaxLaw.LocalRealtyCoverage
namespace TaxLaw.RealEstateLawCases
open Lean

inductive Task where
  | textRealEstate (facts : RealEstateLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textRealEstate (r : RealEstateLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textRealEstate q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textRealEstate x => return .textRealEstate (RealEstateLaw.consequence x)
end TaxLaw.RealEstateLawCases

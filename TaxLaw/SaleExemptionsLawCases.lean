import TaxLaw.LocalExemptionCoverage
namespace TaxLaw.SaleExemptionsLawCases
open Lean

inductive Task where
  | textSaleExemptions (facts : SaleExemptionsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSaleExemptions (r : SaleExemptionsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSaleExemptions q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSaleExemptions x => return .textSaleExemptions (SaleExemptionsLaw.consequence x)
end TaxLaw.SaleExemptionsLawCases

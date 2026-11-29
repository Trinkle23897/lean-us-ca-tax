import TaxLaw.StateExceptionsOnBothForms
namespace TaxLaw.AnnualTaxLawCases
open Lean

inductive Task where
  | homeUtility (facts : AnnualTaxLaw.TwoLenders)
  | citedRentals (facts : AnnualTaxLaw.CitedProperties)
  | textAnnualTax (facts : AnnualTaxLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | homeUtility (r : Personal.Output)
  | citedRentals (r : AnnualTaxLaw.CitedYear)
  | textAnnualTax (r : AnnualTaxLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .homeUtility q => toJson q
    | .citedRentals q => toJson q
    | .textAnnualTax q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .homeUtility x => return .homeUtility (← AnnualTaxLaw.homeReturn x)
  | .citedRentals x => return .citedRentals (← AnnualTaxLaw.rentalsWithNotices x)
  | .textAnnualTax x => return .textAnnualTax (AnnualTaxLaw.consequence x)
end TaxLaw.AnnualTaxLawCases

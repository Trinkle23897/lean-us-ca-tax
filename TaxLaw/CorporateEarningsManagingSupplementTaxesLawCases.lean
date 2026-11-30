import TaxLaw.CorporateEarningsManagingSupplementTaxesExamples
namespace TaxLaw.CorporateEarningsManagingSupplementTaxesLawCases
open Lean

inductive Task where
  | textCorporateEarningsManagingSupplementTaxes (facts : CorporateEarningsManagingSupplementTaxesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCorporateEarningsManagingSupplementTaxes (r : CorporateEarningsManagingSupplementTaxesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCorporateEarningsManagingSupplementTaxes q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCorporateEarningsManagingSupplementTaxes x => return .textCorporateEarningsManagingSupplementTaxes (CorporateEarningsManagingSupplementTaxesLaw.consequence x)
end TaxLaw.CorporateEarningsManagingSupplementTaxesLawCases

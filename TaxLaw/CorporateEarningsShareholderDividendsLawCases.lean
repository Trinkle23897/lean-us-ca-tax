import TaxLaw.CorporateEarningsShareholderDividendsExamples
namespace TaxLaw.CorporateEarningsShareholderDividendsLawCases
open Lean

inductive Task where
  | textCorporateEarningsShareholderDividends (facts : CorporateEarningsShareholderDividendsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCorporateEarningsShareholderDividends (r : CorporateEarningsShareholderDividendsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCorporateEarningsShareholderDividends q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCorporateEarningsShareholderDividends x => return .textCorporateEarningsShareholderDividends (CorporateEarningsShareholderDividendsLaw.consequence x)
end TaxLaw.CorporateEarningsShareholderDividendsLawCases

import TaxLaw.CorporateEarningsExamples
namespace TaxLaw.CorporateEarningsLawCases
open Lean

inductive Task where
  | textCorporateEarnings (facts : CorporateEarningsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCorporateEarnings (r : CorporateEarningsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCorporateEarnings q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCorporateEarnings x => return .textCorporateEarnings (CorporateEarningsLaw.consequence x)
end TaxLaw.CorporateEarningsLawCases

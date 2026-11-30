import TaxLaw.CorporateEarningsRpiiCoverageExamples
namespace TaxLaw.CorporateEarningsRpiiCoverageLawCases
open Lean

inductive Task where
  | textCorporateEarningsRpiiCoverage (facts : CorporateEarningsRpiiCoverageLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textCorporateEarningsRpiiCoverage (r : CorporateEarningsRpiiCoverageLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textCorporateEarningsRpiiCoverage q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textCorporateEarningsRpiiCoverage x => return .textCorporateEarningsRpiiCoverage (CorporateEarningsRpiiCoverageLaw.consequence x)
end TaxLaw.CorporateEarningsRpiiCoverageLawCases

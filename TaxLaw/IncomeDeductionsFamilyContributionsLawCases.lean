import TaxLaw.IncomeDeductionsFamilyContributionsExamples
namespace TaxLaw.IncomeDeductionsFamilyContributionsLawCases
open Lean

inductive Task where
  | textIncomeDeductionsFamilyContributions (facts : IncomeDeductionsFamilyContributionsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textIncomeDeductionsFamilyContributions (r : IncomeDeductionsFamilyContributionsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textIncomeDeductionsFamilyContributions q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textIncomeDeductionsFamilyContributions x => return .textIncomeDeductionsFamilyContributions (IncomeDeductionsFamilyContributionsLaw.consequence x)
end TaxLaw.IncomeDeductionsFamilyContributionsLawCases

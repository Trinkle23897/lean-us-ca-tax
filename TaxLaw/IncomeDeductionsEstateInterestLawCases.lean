import TaxLaw.IncomeDeductionsEstateInterestExamples
namespace TaxLaw.IncomeDeductionsEstateInterestLawCases
open Lean

inductive Task where
  | textIncomeDeductionsEstateInterest (facts : IncomeDeductionsEstateInterestLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textIncomeDeductionsEstateInterest (r : IncomeDeductionsEstateInterestLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textIncomeDeductionsEstateInterest q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textIncomeDeductionsEstateInterest x => return .textIncomeDeductionsEstateInterest (IncomeDeductionsEstateInterestLaw.consequence x)
end TaxLaw.IncomeDeductionsEstateInterestLawCases

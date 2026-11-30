import TaxLaw.IncomeDeductionsYearsAndMethodsExamples
namespace TaxLaw.IncomeDeductionsYearsAndMethodsLawCases
open Lean

inductive Task where
  | textIncomeDeductionsYearsAndMethods (facts : IncomeDeductionsYearsAndMethodsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textIncomeDeductionsYearsAndMethods (r : IncomeDeductionsYearsAndMethodsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textIncomeDeductionsYearsAndMethods q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textIncomeDeductionsYearsAndMethods x => return .textIncomeDeductionsYearsAndMethods (IncomeDeductionsYearsAndMethodsLaw.consequence x)
end TaxLaw.IncomeDeductionsYearsAndMethodsLawCases

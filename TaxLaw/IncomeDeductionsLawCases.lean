import TaxLaw.IncomeDeductionsExamples
namespace TaxLaw.IncomeDeductionsLawCases
open Lean

inductive Task where
  | textIncomeDeductions (facts : IncomeDeductionsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textIncomeDeductions (r : IncomeDeductionsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textIncomeDeductions q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textIncomeDeductions x => return .textIncomeDeductions (IncomeDeductionsLaw.consequence x)
end TaxLaw.IncomeDeductionsLawCases

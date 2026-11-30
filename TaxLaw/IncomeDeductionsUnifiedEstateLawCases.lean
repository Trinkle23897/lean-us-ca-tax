import TaxLaw.IncomeDeductionsUnifiedEstateExamples
namespace TaxLaw.IncomeDeductionsUnifiedEstateLawCases
open Lean

inductive Task where
  | textIncomeDeductionsUnifiedEstate (facts : IncomeDeductionsUnifiedEstateLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textIncomeDeductionsUnifiedEstate (r : IncomeDeductionsUnifiedEstateLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textIncomeDeductionsUnifiedEstate q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textIncomeDeductionsUnifiedEstate x => return .textIncomeDeductionsUnifiedEstate (IncomeDeductionsUnifiedEstateLaw.consequence x)
end TaxLaw.IncomeDeductionsUnifiedEstateLawCases

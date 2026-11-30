import TaxLaw.IncomeDeductionsSeniorCountyExamples
namespace TaxLaw.IncomeDeductionsSeniorCountyLawCases
open Lean

inductive Task where
  | textIncomeDeductionsSeniorCounty (facts : IncomeDeductionsSeniorCountyLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textIncomeDeductionsSeniorCounty (r : IncomeDeductionsSeniorCountyLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textIncomeDeductionsSeniorCounty q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textIncomeDeductionsSeniorCounty x => return .textIncomeDeductionsSeniorCounty (IncomeDeductionsSeniorCountyLaw.consequence x)
end TaxLaw.IncomeDeductionsSeniorCountyLawCases

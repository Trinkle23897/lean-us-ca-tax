import TaxLaw.IncomeDeductionsVoluntaryGiftsExamples
namespace TaxLaw.IncomeDeductionsVoluntaryGiftsLawCases
open Lean

inductive Task where
  | textIncomeDeductionsVoluntaryGifts (facts : IncomeDeductionsVoluntaryGiftsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textIncomeDeductionsVoluntaryGifts (r : IncomeDeductionsVoluntaryGiftsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textIncomeDeductionsVoluntaryGifts q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textIncomeDeductionsVoluntaryGifts x => return .textIncomeDeductionsVoluntaryGifts (IncomeDeductionsVoluntaryGiftsLaw.consequence x)
end TaxLaw.IncomeDeductionsVoluntaryGiftsLawCases

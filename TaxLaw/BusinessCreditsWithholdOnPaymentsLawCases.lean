import TaxLaw.BusinessCreditsWithholdOnPaymentsExamples
namespace TaxLaw.BusinessCreditsWithholdOnPaymentsLawCases
open Lean

inductive Task where
  | textBusinessCreditsWithholdOnPayments (facts : BusinessCreditsWithholdOnPaymentsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsWithholdOnPayments (r : BusinessCreditsWithholdOnPaymentsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsWithholdOnPayments q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsWithholdOnPayments x => return .textBusinessCreditsWithholdOnPayments (BusinessCreditsWithholdOnPaymentsLaw.consequence x)
end TaxLaw.BusinessCreditsWithholdOnPaymentsLawCases

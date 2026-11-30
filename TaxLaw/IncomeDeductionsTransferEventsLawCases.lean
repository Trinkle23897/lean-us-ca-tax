import TaxLaw.IncomeDeductionsTransferEventsExamples
namespace TaxLaw.IncomeDeductionsTransferEventsLawCases
open Lean

inductive Task where
  | textIncomeDeductionsTransferEvents (facts : IncomeDeductionsTransferEventsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textIncomeDeductionsTransferEvents (r : IncomeDeductionsTransferEventsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textIncomeDeductionsTransferEvents q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textIncomeDeductionsTransferEvents x => return .textIncomeDeductionsTransferEvents (IncomeDeductionsTransferEventsLaw.consequence x)
end TaxLaw.IncomeDeductionsTransferEventsLawCases

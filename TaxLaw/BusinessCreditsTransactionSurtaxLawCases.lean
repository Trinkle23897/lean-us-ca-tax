import TaxLaw.BusinessCreditsTransactionSurtaxExamples
namespace TaxLaw.BusinessCreditsTransactionSurtaxLawCases
open Lean

inductive Task where
  | textBusinessCreditsTransactionSurtax (facts : BusinessCreditsTransactionSurtaxLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsTransactionSurtax (r : BusinessCreditsTransactionSurtaxLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsTransactionSurtax q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsTransactionSurtax x => return .textBusinessCreditsTransactionSurtax (BusinessCreditsTransactionSurtaxLaw.consequence x)
end TaxLaw.BusinessCreditsTransactionSurtaxLawCases

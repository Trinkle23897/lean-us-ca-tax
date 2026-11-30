import TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Examples
namespace TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3LawCases
open Lean

inductive Task where
  | textSingleDecisionsSpecificIncomeFromCA_23736_3 (facts : SingleDecisionsSpecificIncomeFromCA_23736_3Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsSpecificIncomeFromCA_23736_3 (r : SingleDecisionsSpecificIncomeFromCA_23736_3Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsSpecificIncomeFromCA_23736_3 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsSpecificIncomeFromCA_23736_3 x => return .textSingleDecisionsSpecificIncomeFromCA_23736_3 (SingleDecisionsSpecificIncomeFromCA_23736_3Law.consequence x)
end TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3LawCases

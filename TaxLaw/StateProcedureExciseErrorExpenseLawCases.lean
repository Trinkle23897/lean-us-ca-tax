import TaxLaw.StateProcedureExciseErrorExpenseExamples
namespace TaxLaw.StateProcedureExciseErrorExpenseLawCases
open Lean

inductive Task where
  | textStateProcedureExciseErrorExpense (facts : StateProcedureExciseErrorExpenseLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureExciseErrorExpense (r : StateProcedureExciseErrorExpenseLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureExciseErrorExpense q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureExciseErrorExpense x => return .textStateProcedureExciseErrorExpense (StateProcedureExciseErrorExpenseLaw.consequence x)
end TaxLaw.StateProcedureExciseErrorExpenseLawCases

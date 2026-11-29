import TaxLaw.OperatingCreditsOfCorporations
namespace TaxLaw.ExpenseLawCases
open Lean

inductive Task where
  | soleAccess (facts : ExpenseLaw.AccessibleTrade)
  | soleResearch (facts : ExpenseLaw.ResearchTrade)
  | textExpense (facts : ExpenseLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | soleAccess (r : ExpenseLaw.BusinessReport)
  | soleResearch (r : ExpenseLaw.ResearchOwner)
  | textExpense (r : ExpenseLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .soleAccess q => toJson q
    | .soleResearch q => toJson q
    | .textExpense q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .soleAccess x => return .soleAccess (← ExpenseLaw.accessibleTrade x)
  | .soleResearch x => return .soleResearch (← ExpenseLaw.researchTrade x)
  | .textExpense x => return .textExpense (ExpenseLaw.consequence x)
end TaxLaw.ExpenseLawCases

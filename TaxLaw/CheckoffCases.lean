import TaxLaw.CampaignAccounts
namespace TaxLaw.CheckoffCases
open Lean

inductive Task where
  | voluntaryReturn (facts : Checkoff.ReturnChoices)
  | primaryFund (facts : Checkoff.Primary)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | voluntaryReturn (r : Checkoff.CashResult)
  | primaryFund (r : Checkoff.Matching)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .voluntaryReturn q => toJson q
    | .primaryFund q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .voluntaryReturn x => return .voluntaryReturn (← Checkoff.donated x)
  | .primaryFund x => return .primaryFund (← Checkoff.matchPrimary x)
end TaxLaw.CheckoffCases

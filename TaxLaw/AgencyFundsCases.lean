import TaxLaw.CoalDefault
namespace TaxLaw.AgencyFundsCases
open Lean

inductive Task where
  | trustSplit (facts : AgencyFunds.DepositCheck)
  | retirePlan (facts : AgencyFunds.PlanCheck)
  | coalDefault (facts : AgencyFunds.CoalDelay)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | trustSplit (r : AgencyFunds.TrustResult)
  | retirePlan (r : AgencyFunds.PlanAnswer)
  | coalDefault (r : AgencyFunds.CoalInvoice)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .trustSplit q => toJson q
    | .retirePlan q => toJson q
    | .coalDefault q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .trustSplit x => return .trustSplit (← AgencyFunds.checkDeposit x)
  | .retirePlan x => return .retirePlan (← AgencyFunds.classifyPlan x)
  | .coalDefault x => return .coalDefault (← AgencyFunds.penalty x)
end TaxLaw.AgencyFundsCases

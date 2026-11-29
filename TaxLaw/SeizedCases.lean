import TaxLaw.ReferredDebts
namespace TaxLaw.SeizedCases
open Lean

inductive Task where
  | warrantScreen (facts : DueProcess.Orders)
  | securityOwner (facts : DueProcess.ThirdParty)
  | saleRedemption (facts : DueProcess.PropertySale)
  | disasterDemand (facts : DueProcess.Demand)
  | debtOffset (facts : DueProcess.Balance)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | warrantScreen (r : DueProcess.Bars)
  | securityOwner (r : DueProcess.Remedies)
  | saleRedemption (r : DueProcess.Outcome)
  | disasterDemand (r : DueProcess.Timing)
  | debtOffset (r : DueProcess.Applied)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .warrantScreen q => toJson q
    | .securityOwner q => toJson q
    | .saleRedemption q => toJson q
    | .disasterDemand q => toJson q
    | .debtOffset q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .warrantScreen x => return .warrantScreen (← DueProcess.protect x)
  | .securityOwner x => return .securityOwner (← DueProcess.remedies x)
  | .saleRedemption x => return .saleRedemption (← DueProcess.realtySeizure x)
  | .disasterDemand x => return .disasterDemand (← DueProcess.testDemand x)
  | .debtOffset x => return .debtOffset (← DueProcess.assessOther x)
end TaxLaw.SeizedCases

import TaxLaw.FireAssessment
namespace TaxLaw.ConditionalCases
open Lean

inductive Task where
  | periodicals (facts : Conditional.Business)
  | duesSpread (facts : Conditional.Transition)
  | zoneTenant (facts : Conditional.Tenant)
  | saleDocument (facts : Conditional.Inquiry)
  | firePortions (facts : Conditional.SameCounty)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | periodicals (r : Conditional.Result)
  | duesSpread (r : Conditional.DuesTax)
  | zoneTenant (r : Conditional.TenantResult)
  | saleDocument (r : Conditional.Exposure)
  | firePortions (r : Conditional.TransferResult)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .periodicals q => toJson q
    | .duesSpread q => toJson q
    | .zoneTenant q => toJson q
    | .saleDocument q => toJson q
    | .firePortions q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .periodicals x => return .periodicals (← Conditional.file x)
  | .duesSpread x => return .duesSpread (← Conditional.dues2025 x)
  | .zoneTenant x => return .zoneTenant (← Conditional.tenantTest x)
  | .saleDocument x => return .saleDocument (← Conditional.exposure x)
  | .firePortions x => return .firePortions (← Conditional.afterFire x)
end TaxLaw.ConditionalCases

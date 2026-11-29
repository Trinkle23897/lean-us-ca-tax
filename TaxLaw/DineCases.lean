import TaxLaw.CounterOrders
namespace TaxLaw.DineCases
open Lean

inductive Task where
  | foodOrder (facts : Dine.Order)
  | giftPrice (facts : Dine.Box)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | foodOrder (r : Dine.Summary)
  | giftPrice (r : Dine.BoxTotal)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .foodOrder q => toJson q
    | .giftPrice q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .foodOrder x => return .foodOrder (← Dine.calculate x)
  | .giftPrice x => return .giftPrice (← Dine.pack x)
end TaxLaw.DineCases

import TaxLaw.SeparateFilings
namespace TaxLaw.ChildRatesCases
open Lean

inductive Task where
  | childInvest (facts : ChildRates.Returns)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | childInvest (r : ChildRates.Taxes)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .childInvest q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .childInvest x => return .childInvest (← ChildRates.returns x)
end TaxLaw.ChildRatesCases

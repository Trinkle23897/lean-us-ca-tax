import TaxLaw.TradePartCases
namespace TaxLaw.TradePartsCases
open Lean

inductive Task where
  | qbiTransfer (facts : TradeParts.Case)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | qbiTransfer (r : TradeParts.Sheet)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .qbiTransfer q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .qbiTransfer x => return .qbiTransfer (← TradeParts.deduction x)
end TaxLaw.TradePartsCases

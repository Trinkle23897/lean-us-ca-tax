import TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Examples
namespace TaxLaw.SingleDecisionsSpecificTradeFromCA_6043LawCases
open Lean

inductive Task where
  | textSingleDecisionsSpecificTradeFromCA_6043 (facts : SingleDecisionsSpecificTradeFromCA_6043Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsSpecificTradeFromCA_6043 (r : SingleDecisionsSpecificTradeFromCA_6043Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsSpecificTradeFromCA_6043 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsSpecificTradeFromCA_6043 x => return .textSingleDecisionsSpecificTradeFromCA_6043 (SingleDecisionsSpecificTradeFromCA_6043Law.consequence x)
end TaxLaw.SingleDecisionsSpecificTradeFromCA_6043LawCases

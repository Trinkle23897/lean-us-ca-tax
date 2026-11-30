import TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Examples
namespace TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5LawCases
open Lean

inductive Task where
  | textSingleDecisionsSpecificOtherStateFromCA_6368_5 (facts : SingleDecisionsSpecificOtherStateFromCA_6368_5Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsSpecificOtherStateFromCA_6368_5 (r : SingleDecisionsSpecificOtherStateFromCA_6368_5Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsSpecificOtherStateFromCA_6368_5 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsSpecificOtherStateFromCA_6368_5 x => return .textSingleDecisionsSpecificOtherStateFromCA_6368_5 (SingleDecisionsSpecificOtherStateFromCA_6368_5Law.consequence x)
end TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5LawCases

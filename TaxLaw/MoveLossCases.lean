import TaxLaw.MoveWithNOL
namespace TaxLaw.MoveLossCases
open Lean

inductive Task where
  | moveWithLoss (facts : MoveLoss.WagesAndLoss)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | moveWithLoss (r : MoveLoss.Result)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .moveWithLoss q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .moveWithLoss x => return .moveWithLoss (← MoveLoss.file x)
end TaxLaw.MoveLossCases

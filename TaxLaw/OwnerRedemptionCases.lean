import TaxLaw.AbstractRedemption
namespace TaxLaw.OwnerRedemptionCases
open Lean

inductive Task where
  | redeemSum (facts : OwnerRedemption.Arrears)
  | arrearsStep (facts : OwnerRedemption.Stage)
  | arrearsDelay (facts : OwnerRedemption.Disaster)
  | arrearsError (facts : OwnerRedemption.ErrorClaim)
  | arrearsPiece (facts : OwnerRedemption.Parcels)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | redeemSum (r : OwnerRedemption.Payoff)
  | arrearsStep (r : OwnerRedemption.StageResult)
  | arrearsDelay (r : OwnerRedemption.Delay)
  | arrearsError (r : OwnerRedemption.Defect)
  | arrearsPiece (r : OwnerRedemption.Allocation)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .redeemSum q => toJson q
    | .arrearsStep q => toJson q
    | .arrearsDelay q => toJson q
    | .arrearsError q => toJson q
    | .arrearsPiece q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .redeemSum x => return .redeemSum (← OwnerRedemption.payoff x)
  | .arrearsStep x => return .arrearsStep (← OwnerRedemption.planStage x)
  | .arrearsDelay x => return .arrearsDelay (← OwnerRedemption.disaster x)
  | .arrearsError x => return .arrearsError (← OwnerRedemption.correction x)
  | .arrearsPiece x => return .arrearsPiece (← OwnerRedemption.separate x)
end TaxLaw.OwnerRedemptionCases

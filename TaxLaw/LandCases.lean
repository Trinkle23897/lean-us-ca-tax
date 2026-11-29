import TaxLaw.PastCounty
namespace TaxLaw.LandCases
open Lean

inductive Task where
  | payerHome (facts : Parcel.HomePayments)
  | fireTime (facts : Parcel.BothStages)
  | januaryLoss (facts : Parcel.Wildfire)
  | purchaseBundle (facts : Parcel.Portfolio)
  | publicPossession (facts : Parcel.Contract)
  | pastRoyalty (facts : Parcel.Legacy)
  | parcelEvidence (facts : Parcel.AssessmentAppeal)
  | historicGrant (facts : Weather.Application)
  | oldOwner (facts : Weather.Resident)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | payerHome (r : Parcel.PaidHome)
  | fireTime (r : Parcel.ChangedBill)
  | januaryLoss (r : Parcel.WildReport)
  | purchaseBundle (r : Parcel.Appraised)
  | publicPossession (r : Parcel.Notice)
  | pastRoyalty (r : Parcel.LeaseValue)
  | parcelEvidence (r : Parcel.EvidenceReport)
  | historicGrant (r : Weather.GrantResult)
  | oldOwner (r : Weather.Postpone)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .payerHome q => toJson q
    | .fireTime q => toJson q
    | .januaryLoss q => toJson q
    | .purchaseBundle q => toJson q
    | .publicPossession q => toJson q
    | .pastRoyalty q => toJson q
    | .parcelEvidence q => toJson q
    | .historicGrant q => toJson q
    | .oldOwner q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .payerHome x => return .payerHome (← Parcel.paidHome x)
  | .fireTime x => return .fireTime (← Parcel.reassessAndPostpone x)
  | .januaryLoss x => return .januaryLoss (← Parcel.january x)
  | .purchaseBundle x => return .purchaseBundle (← Parcel.assign x)
  | .publicPossession x => return .publicPossession (← Parcel.missing x)
  | .pastRoyalty x => return .pastRoyalty (← Parcel.legacy x)
  | .parcelEvidence x => return .parcelEvidence (← Parcel.argue x)
  | .historicGrant x => return .historicGrant (← Weather.settle x)
  | .oldOwner x => return .oldOwner (← Weather.original x)
end TaxLaw.LandCases

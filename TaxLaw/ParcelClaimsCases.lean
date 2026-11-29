import TaxLaw.ExemptionEvidence
namespace TaxLaw.ParcelClaimsCases
open Lean

inductive Task where
  | onePaidProperty (facts : ParcelClaims.Settled)
  | ratingDeadline (facts : ParcelClaims.VeteranClaim)
  | charityTiming (facts : ParcelClaims.EntityClaim)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | onePaidProperty (r : Parcel.PaidHome)
  | ratingDeadline (r : ParcelClaims.Cancellation)
  | charityTiming (r : ParcelClaims.RollCorrection)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .onePaidProperty q => toJson q
    | .ratingDeadline q => toJson q
    | .charityTiming q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .onePaidProperty x => return .onePaidProperty (← ParcelClaims.paid x)
  | .ratingDeadline x => return .ratingDeadline (← ParcelClaims.cancellation x)
  | .charityTiming x => return .charityTiming (← ParcelClaims.returned x)
end TaxLaw.ParcelClaimsCases

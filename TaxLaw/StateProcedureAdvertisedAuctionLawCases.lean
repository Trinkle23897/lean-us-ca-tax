import TaxLaw.StateProcedureAdvertisedAuctionExamples
namespace TaxLaw.StateProcedureAdvertisedAuctionLawCases
open Lean

inductive Task where
  | textStateProcedureAdvertisedAuction (facts : StateProcedureAdvertisedAuctionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureAdvertisedAuction (r : StateProcedureAdvertisedAuctionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureAdvertisedAuction q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureAdvertisedAuction x => return .textStateProcedureAdvertisedAuction (StateProcedureAdvertisedAuctionLaw.consequence x)
end TaxLaw.StateProcedureAdvertisedAuctionLawCases

import TaxLaw.ShippingTaxes
namespace TaxLaw.RefundableFuelCases
open Lean

inductive Task where
  | energyChoice (facts : SpecialExcise.Energy)
  | previousFuel (facts : SpecialExcise.FuelRecovery)
  | motorCredits (facts : SpecialExcise.Consumed)
  | truckUse (facts : SpecialExcise.RoadUse)
  | airCharges (facts : SpecialExcise.Transit)
  | listedBuyback (facts : SpecialExcise.Buyback)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | energyChoice (r : SpecialExcise.CreditShare)
  | previousFuel (r : SpecialExcise.FuelBalance)
  | motorCredits (r : SpecialExcise.Replenish)
  | truckUse (r : SpecialExcise.RoadTax)
  | airCharges (r : SpecialExcise.Ticket)
  | listedBuyback (r : SpecialExcise.Issuer)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .energyChoice q => toJson q
    | .previousFuel q => toJson q
    | .motorCredits q => toJson q
    | .truckUse q => toJson q
    | .airCharges q => toJson q
    | .listedBuyback q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .energyChoice x => return .energyChoice (← SpecialExcise.oneElection x)
  | .previousFuel x => return .previousFuel (← SpecialExcise.priorFuel x)
  | .motorCredits x => return .motorCredits (← SpecialExcise.quarters x)
  | .truckUse x => return .truckUse (← SpecialExcise.vehicleReview x)
  | .airCharges x => return .airCharges (← SpecialExcise.flightCharge x)
  | .listedBuyback x => return .listedBuyback (← SpecialExcise.issuer x)
end TaxLaw.RefundableFuelCases

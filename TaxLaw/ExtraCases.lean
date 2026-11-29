import TaxLaw.LocalEnergy
namespace TaxLaw.ExtraCases
open Lean

inductive Task where
  | carrierInvoice (facts : Levy.Fleet)
  | levyPlan (facts : Levy.Measure)
  | rateExcess (facts : Levy.Petition)
  | caltrainPower (facts : Levy.Corridor)
  | equalSeats (facts : Levy.Education)
  | roomTax (facts : Levy.Visit)
  | purchaseHotel (facts : Levy.HotelSale)
  | groceries (facts : Levy.Surcharge)
  | utilityLevy (facts : Levy.Energy)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | carrierInvoice (r : Levy.PermitTotal)
  | levyPlan (r : Levy.ElectionOutcome)
  | rateExcess (r : Levy.Relief)
  | caltrainPower (r : Levy.RailVote)
  | equalSeats (r : Levy.EducationOutcome)
  | roomTax (r : Levy.Stay)
  | purchaseHotel (r : Levy.Exposure)
  | groceries (r : Levy.Grocery)
  | utilityLevy (r : Levy.UtilityDue)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .carrierInvoice q => toJson q
    | .levyPlan q => toJson q
    | .rateExcess q => toJson q
    | .caltrainPower q => toJson q
    | .equalSeats q => toJson q
    | .roomTax q => toJson q
    | .purchaseHotel q => toJson q
    | .groceries q => toJson q
    | .utilityLevy q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .carrierInvoice x => return .carrierInvoice (← Levy.invoice x)
  | .levyPlan x => return .levyPlan (← Levy.election x)
  | .rateExcess x => return .rateExcess (← Levy.for2025 x)
  | .caltrainPower x => return .caltrainPower (← Levy.train x)
  | .equalSeats x => return .equalSeats (← Levy.schoolBoard x)
  | .roomTax x => return .roomTax (← Levy.occupy x)
  | .purchaseHotel x => return .purchaseHotel (← Levy.transferHotel x)
  | .groceries x => return .groceries (← Levy.grocer x)
  | .utilityLevy x => return .utilityLevy (← Levy.powerBill x)
end TaxLaw.ExtraCases

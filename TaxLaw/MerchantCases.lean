import TaxLaw.EarlyHiring
namespace TaxLaw.MerchantCases
open Lean

inductive Task where
  | prepaySales (facts : Merchants.AdvanceCase)
  | advanceInterest (facts : Merchants.Change)
  | salesHeld (facts : Merchants.Retained)
  | useNotice (facts : Merchants.Posted)
  | dieselOffset (facts : Merchants.DieselSale)
  | buyerWithhold (facts : Merchants.Succession)
  | shutdownOffice (facts : Merchants.Closed)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | prepaySales (r : Merchants.Bill)
  | advanceInterest (r : Merchants.InterestResult)
  | salesHeld (r : Merchants.Held)
  | useNotice (r : Merchants.ClockAnswer)
  | dieselOffset (r : Merchants.FuelBalance)
  | buyerWithhold (r : Merchants.Clearance)
  | shutdownOffice (r : Merchants.Officer)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .prepaySales q => toJson q
    | .advanceInterest q => toJson q
    | .salesHeld q => toJson q
    | .useNotice q => toJson q
    | .dieselOffset q => toJson q
    | .buyerWithhold q => toJson q
    | .shutdownOffice q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .prepaySales x => return .prepaySales (← Merchants.checkAdvance x)
  | .advanceInterest x => return .advanceInterest (← Merchants.assess x)
  | .salesHeld x => return .salesHeld (← Merchants.fine x)
  | .useNotice x => return .useNotice (← Merchants.testNotice x)
  | .dieselOffset x => return .dieselOffset (← Merchants.retailOffset x)
  | .buyerWithhold x => return .buyerWithhold (← Merchants.clearance x)
  | .shutdownOffice x => return .shutdownOffice (← Merchants.windDown x)
end TaxLaw.MerchantCases

import TaxLaw.DieselVendor
namespace TaxLaw.ExciseReimbursementCases
open Lean

inductive Task where
  | refundLimits (facts : ExciseReimbursement.RefundFacts)
  | dieselBalance (facts : ExciseReimbursement.Reimburse)
  | damagedStock (facts : ExciseReimbursement.LostStock)
  | motorAward (facts : ExciseReimbursement.FuelAward)
  | workFuel (facts : ExciseReimbursement.WorkFuel)
  | ultimateDealer (facts : ExciseReimbursement.Vendor)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | refundLimits (r : ExciseReimbursement.ThreeClocks)
  | dieselBalance (r : ExciseReimbursement.Allocated)
  | damagedStock (r : ExciseReimbursement.LostRefund)
  | motorAward (r : ExciseReimbursement.SettlementAmount)
  | workFuel (r : ExciseReimbursement.BothFuels)
  | ultimateDealer (r : ExciseReimbursement.Entitlement)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .refundLimits q => toJson q
    | .dieselBalance q => toJson q
    | .damagedStock q => toJson q
    | .motorAward q => toJson q
    | .workFuel q => toJson q
    | .ultimateDealer q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .refundLimits x => return .refundLimits (← ExciseReimbursement.filing x)
  | .dieselBalance x => return .dieselBalance (← ExciseReimbursement.dieselExcess x)
  | .damagedStock x => return .damagedStock (ExciseReimbursement.disaster x)
  | .motorAward x => return .motorAward (ExciseReimbursement.fuels x)
  | .workFuel x => return .workFuel (← ExciseReimbursement.account x)
  | .ultimateDealer x => return .ultimateDealer (← ExciseReimbursement.certificateCase x)
end TaxLaw.ExciseReimbursementCases

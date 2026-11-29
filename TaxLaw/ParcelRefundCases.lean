import TaxLaw.PropertyRefundSuit
namespace TaxLaw.ParcelRefundCases
open Lean

inductive Task where
  | refundRecovery (facts : ParcelRefund.Received)
  | refundAssess (facts : ParcelRefund.Request)
  | refundInterest (facts : ParcelRefund.InterestFacts)
  | refundCourt (facts : ParcelRefund.Suit)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | refundRecovery (r : ParcelRefund.Recovery)
  | refundAssess (r : ParcelRefund.Assessment)
  | refundInterest (r : ParcelRefund.InterestResult)
  | refundCourt (r : ParcelRefund.ProcedureStatus)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .refundRecovery q => toJson q
    | .refundAssess q => toJson q
    | .refundInterest q => toJson q
    | .refundCourt q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .refundRecovery x => return .refundRecovery (← ParcelRefund.recoveredIncome x)
  | .refundAssess x => return .refundAssess (← ParcelRefund.assess x)
  | .refundInterest x => return .refundInterest (← ParcelRefund.interest x)
  | .refundCourt x => return .refundCourt (← ParcelRefund.refundAction x)
end TaxLaw.ParcelRefundCases

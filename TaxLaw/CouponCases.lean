import TaxLaw.CouponProofs
namespace TaxLaw.CouponCases
open Lean

inductive Task where
  | stripped (facts : Coupon.Case)
  | caCoupon (facts : Coupon.StateQuestion)
  | stripInvestor (facts : Coupon.Investor)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | stripped (r : Coupon.Result)
  | caCoupon (r : Coupon.StateReply)
  | stripInvestor (r : Coupon.Tax)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .stripped q => toJson q
    | .caCoupon q => toJson q
    | .stripInvestor q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .stripped x => return .stripped (Coupon.determine x)
  | .caCoupon x => return .caCoupon (Coupon.answer x)
  | .stripInvestor x => return .stripInvestor (← Coupon.file x)
end TaxLaw.CouponCases

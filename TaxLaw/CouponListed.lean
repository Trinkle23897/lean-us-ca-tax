import TaxLaw.CouponOwner
import TaxLaw.ListedRule
namespace TaxLaw.Coupon
open Lean
theorem purchase_prices (basis d : Nat) (date : California.Date) (p : Lot)
    (nz : d > 0) (owned : p.disposed = false) :
    let s := share basis d date p
    Lists.read (.quantity .excessIfAny) [1,2] ⟨some true,.amounts d
         [(1,↑(p.payoff*d)),(2,↑s.basisNum)]⟩ =
      .resolved (.amount ⟨s.oidNum.getD 0,d⟩) := by
  simp [Lists.read,Lists.select,Lists.Values.positions,Lists.amount,Lists.Operator.arityOk,
        show d ≠ 0 by omega,share,owned]
  omega

theorem stripping_sums (s : Disposing) :
    Lists.read (.quantity .sum) [6,7]
      ⟨some true,.amounts 1 [(6,if s.taxExempt1275a3 then 0 else couponIncome s),(7,discountIncome s)]⟩
        = .resolved (.amount ⟨included s,1⟩) ∧
    (s.taxExempt1275a3 → Lists.read (.quantity .sum) [18,19]
      ⟨some true,.amounts 1 [(18,unpaid s),(19,discountIncome s)]⟩
        = .resolved (.amount ⟨increase s,1⟩)) := by
  cases h : s.taxExempt1275a3 <;>
    simp [Lists.read,Lists.select,Lists.Values.positions,Lists.amount,Lists.Operator.arityOk,
          included,increase,h]

theorem exempt_price (q : Note) (h : consistent q) :
    Lists.read (.quantity .lesser) [23,24]
      ⟨some true,.amounts q.periodRateDenominator [(23,selectedOriginal q),(24,q.purchaseRate)]⟩
        = .resolved (.amount ⟨rate q,q.periodRateDenominator⟩) ∧
    Lists.read (.quantity .excess) [21,22]
      ⟨some true,.amounts 1 [(21,q.dueCents),(22,present q (rate q))]⟩
        = .resolved (.amount ⟨(divide q true).exemptOID,1⟩) := by
  have d : q.periodRateDenominator ≠ 0 ∧ hypothetical q ≤ q.dueCents := by
    simp only [consistent,Bool.and_eq_true,decide_eq_true_eq] at h
    grind
  constructor
  · simp [Lists.read,Lists.select,Lists.Values.positions,Lists.amount,Lists.Operator.arityOk,d.1,rate]
    omega
  · change Lists.read _ _ ⟨_,.amounts _ [(21,_),(22,↑(hypothetical q))]⟩ = _
    simp [Lists.read,Lists.select,Lists.Values.positions,Lists.amount,Lists.Operator.arityOk,
          divide,exemptPart,Nat.not_lt.mpr d.2]
    omega
end TaxLaw.Coupon

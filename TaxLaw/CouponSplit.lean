import TaxLaw.CouponIssuer
namespace TaxLaw.Coupon
open Lean
open California (Date)
-- Cents. Retain a common denominator for every lot. Rounding individual
-- lots would fail to conserve basis, e.g. one cent split three ways.
structure Lot where
  key : Nat
  kind : Asset
  payoff : Nat
  fmvOnDay : Nat
  disposed : Bool
  deriving FromJson, ToJson, Repr, DecidableEq

structure Share where
  lot : Lot
  basisNum : Nat
  acquisition : Option Date
  oidNum : Option Nat
  deriving Repr, ToJson, DecidableEq

def values (ps : List Lot) := (ps.map Lot.fmvOnDay).sum

def share (totalBasis denominator : Nat) (d : Date) (p : Lot) : Share :=
  let num := totalBasis*p.fmvOnDay
  ⟨p,num,if p.disposed then none else some d,
    if p.disposed then none else some (p.payoff*denominator-num)⟩

def allocate (basis : Nat) (d : Date) (ps : List Lot) :=
  ps.map (share basis (values ps) d)

theorem conserved (b : Nat) (d : Date) (ps : List Lot) :
    ((allocate b d ps).map Share.basisNum).sum = b*values ps := by
  have h (den : Nat) (xs : List Lot) :
      ((xs.map (share b den d)).map Share.basisNum).sum = b*values xs := by
    induction xs with
    | nil => simp [values]
    | cons p xs ih => simp only [List.map_cons,List.sum_cons,ih,share,values,Nat.mul_add]
  exact h (values ps) ps

-- §1286(a), (b)(4) and concluding sentence. Purchased or retained
-- items carry their purchase particulars through reference-basis transfers.
def inherited (reference : Bool) (old next : Share) := if reference then old else next

theorem deemed_issue (b den : Nat) (d : Date) (p : Lot) (next : Share) :
    let x := inherited true (share b den d p) next
    x.basisNum = b*p.fmvOnDay ∧
    (x.acquisition = some d ↔ ¬p.disposed) ∧
    (x.oidNum = some (p.payoff*den-x.basisNum) ↔ ¬p.disposed) := by
  cases h : p.disposed <;> simp [inherited,share,h]

structure Position where
  date : Date
  priceOrAdjustedBasis : Nat
  items : List Lot
  everyLotValuedAndIncluded : Bool
  deriving Repr, FromJson, ToJson

structure Disposing where
  taxExempt1275a3 : Bool
  accruedWhileHeld : Nat
  interestEarlierIncluded : Nat
  unpaidInterest : Nat
  unpaidEarlierInBasis : Nat
  accruedMarketDiscount : Nat
  discountEarlierIncluded : Nat
  deriving Repr, FromJson, ToJson

def couponIncome (s : Disposing) := s.accruedWhileHeld-s.interestEarlierIncluded
def discountIncome (s : Disposing) := s.accruedMarketDiscount-s.discountEarlierIncluded
def unpaid (s : Disposing) := s.unpaidInterest-s.unpaidEarlierInBasis

def included (s : Disposing) :=
  (if s.taxExempt1275a3 then 0 else couponIncome s)+discountIncome s
def increase (s : Disposing) :=
  if s.taxExempt1275a3 then unpaid s+discountIncome s else included s

theorem no_double_inclusion (s : Disposing) :
    (s.taxExempt1275a3 → included s = discountIncome s ∧
                           increase s = included s+unpaid s) ∧
    (¬s.taxExempt1275a3 → increase s = included s ∧
                           included s = couponIncome s+discountIncome s) ∧
    (s.discountEarlierIncluded = s.accruedMarketDiscount → discountIncome s = 0) := by
  cases h : s.taxExempt1275a3 <;> simp [increase,included,discountIncome,h,Nat.add_comm] <;> omega
end TaxLaw.Coupon

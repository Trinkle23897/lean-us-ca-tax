import TaxLaw.CouponRate
namespace TaxLaw.Coupon
open Lean
open California (Date)

-- Round endpoints in cents. Use the actual final redemption amount
-- at maturity. No repeated compounding of rounded period amounts.
def ending (q : Note) (principal yieldNum i : Nat) :=
  if i == 0 then principal else if i ≥ q.periods then q.dueCents
  else Markets.scaled principal ((q.periodRateDenominator+yieldNum)^i)
    (q.periodRateDenominator^i)

structure Bucket where
  exemptCents : Nat
  taxableCents : Nat
  otherCents : Nat
  deriving Repr, ToJson, DecidableEq

def Bucket.oid (b : Bucket) := b.exemptCents+b.taxableCents
def Bucket.add (a b : Bucket) : Bucket :=
  ⟨a.exemptCents+b.exemptCents,a.taxableCents+b.taxableCents,a.otherCents+b.otherCents⟩
def Bucket.minus (a b : Bucket) : Bucket :=
  ⟨a.exemptCents-b.exemptCents,a.taxableCents-b.taxableCents,a.otherCents-b.otherCents⟩
def Bucket.below (a b : Bucket) :=
  a.exemptCents ≤ b.exemptCents && a.taxableCents ≤ b.taxableCents && a.otherCents ≤ b.otherCents

def toDate (q : Note) (exemptSource : Bool) (i : Nat) : Bucket :=
  let all := ending q q.purchasedCents q.purchaseRate i - q.purchasedCents
  let excluded := if exemptSource then ending q (hypothetical q) (rate q) i - hypothetical q else 0
  let rest := all-excluded
  if exception q exemptSource then ⟨excluded,0,rest⟩ else ⟨excluded,rest,0⟩

theorem first_to_maturity (q : Note) (us : Bool) (n : q.periods > 0) :
    let p := divide q us
    toDate q us 0 = ⟨0,0,0⟩ ∧ toDate q us q.periods = ⟨p.exemptOID,p.taxableOID,p.otherDiscount⟩ := by
  simp only [toDate,ending,divide,total,exemptPart]
  cases us <;> simp [show q.periods ≠ 0 by omega] <;> grind

-- If any individual period would have a negative taxable component,
-- stop the annual return. Do not silently replace a signed amount by 0.
def ordered (q : Note) (us : Bool) (i : Nat) :=
  let a := toDate q us i
  let b := toDate q us (i+1)
  a.below b &&
  b.oid+b.otherCents+q.purchasedCents == ending q q.purchasedCents q.purchaseRate (i+1)

def schedule (q : Note) (u : Bool) :=
  (List.range q.periods).all (ordered q u)

theorem accurate_endpoints (q : Note) (u : Bool) (h : schedule q u)
    (i : Nat) (h' : i < q.periods) :
    let a := toDate q u i
    let b := toDate q u (i+1)
    a.add (b.minus a) = b ∧
      q.purchasedCents + b.oid + b.otherCents = ending q q.purchasedCents q.purchaseRate (i+1) := by
  have z := List.all_eq_true.mp h i (List.mem_range.mpr h')
  simp only [ordered,Bucket.below,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at z
  constructor
  · simp only [Bucket.minus,Bucket.add,Nat.add_sub_of_le z.1.1.1,
      Nat.add_sub_of_le z.1.1.2,Nat.add_sub_of_le z.1.2]
  · omega
end TaxLaw.Coupon

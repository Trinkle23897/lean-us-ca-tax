import TaxLaw.TransferPrice
import TaxLaw.SaltTiming
namespace TaxLaw.RealLaw
open Lean
open California (Date)
-- Annual tax is in whole dollars for one uniform period. §164(d)
-- compares the transfer date to the PROPERTY tax year. The personal
-- return additionally checks the payment year. The ratio is exact.
structure Portion where
  denominator : Nat
  myNumerator : Nat
  deniedHere : Nat
  cashPaymentDate : Option Date
  dollarsRounded : Nat
  deriving Repr,ToJson,DecidableEq
def uniformYear (x : SALT.Transfer) :=
  x.first.valid && x.last.valid && x.sale.valid2025 && x.paidOn.all (·.valid) &&
  x.first.stamp ≤ x.sale.stamp && x.sale.stamp ≤ x.last.stamp &&
  SALT.earlier x < SALT.days x && SALT.days x ≤ 366
def prorate (x : SALT.Transfer) : Option Portion :=
  if uniformYear x then
    let notMine := SALT.denied (if x.isSeller then SALT.buyerPart x else SALT.sellerPart x) .realAllocatedToOther
    some ⟨SALT.days x,SALT.numerator x,notMine,SALT.imputedPayment x,SALT.prorated x⟩
  else none
def Allocated (x : SALT.Transfer) (p : Portion) : Prop :=
  let daysMine := if x.isSeller then SALT.earlier x else SALT.days x - SALT.earlier x
  p.denominator = SALT.days x ∧ p.myNumerator = daysMine*x.annual ∧
  p.deniedHere+p.myNumerator = p.denominator*x.annual ∧
  p.cashPaymentDate = (if x.isSeller = x.sellerLiableOrHeldWhenLienIfNeither then x.paidOn else some x.sale) ∧
  p.dollarsRounded = (p.myNumerator*2+p.denominator)/(2*p.denominator)
theorem day_of_closing (x : SALT.Transfer) (p : Portion) :
    prorate x = some p ↔ uniformYear x ∧ Allocated x p := by
  have a := SALT.allocation_conserves x
  by_cases h : uniformYear x
  · have le : SALT.earlier x ≤ SALT.days x := by grind [uniformYear]
    have d : SALT.imputedPayment x =
        (if x.isSeller = x.sellerLiableOrHeldWhenLienIfNeither then x.paidOn else some x.sale) := by
      simp [SALT.imputedPayment]
    have e : SALT.numerator x =
             (if x.isSeller then SALT.earlier x else SALT.days x-SALT.earlier x)*x.annual := by
      unfold SALT.numerator SALT.buyerPart SALT.sellerPart
      cases x.isSeller <;> simp [Nat.min_eq_left le,Nat.sub_mul]
    have j : (if x.isSeller then SALT.buyerPart x else SALT.sellerPart x)+SALT.numerator x =
                SALT.days x*x.annual := by
      unfold SALT.numerator
      cases x.isSeller <;> simp <;> omega
    simp only [prorate,h,↓reduceIte,Option.some.injEq,true_and,Allocated,←e,←d,SALT.denied]
    cases p
    simp only [Portion.mk.injEq,SALT.prorated]
    grind
  · simp [prorate,h]
def othersShare (x : SALT.Transfer) := (prorate x).map fun z => (z.deniedHere,z.denominator)
theorem other_taxpayer (x : SALT.Transfer) (v : Nat × Nat) :
    othersShare x = some v ↔ uniformYear x ∧
       v.1 + SALT.numerator x = (SALT.days x)*x.annual ∧ v.2 = SALT.days x := by
  have a := SALT.allocation_conserves x
  cases v
  unfold othersShare prorate SALT.numerator SALT.denied
  cases uniformYear x <;> cases x.isSeller <;> simp <;> omega
theorem closing_counts_once (x : SALT.Transfer) (r : Portion) (ok : prorate x = some r) :
    othersShare x = some (r.deniedHere,r.denominator) ∧
    r.deniedHere+r.myNumerator = r.denominator*x.annual ∧ SALT.prorated x = r.dollarsRounded ∧
    SALT.imputedPayment x = r.cashPaymentDate := by
  have h := (day_of_closing x r).mp ok
  refine ⟨by unfold othersShare; rw [ok];rfl,h.2.2.2.1,?_⟩
  simp [prorate,h.1] at ok
  rw [←ok];exact ⟨rfl,rfl⟩

def irsClosing (seller : Bool) : SALT.Transfer :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,⟨2025,9,1⟩,730,seller,true,some ⟨2025,8,15⟩⟩
theorem pub530_example :
    (prorate (irsClosing false)).map (·.dollarsRounded) = some 244 ∧
    (prorate (irsClosing true)).map (·.dollarsRounded) = some 486 ∧
    (prorate (irsClosing false)).bind (·.cashPaymentDate) = some ⟨2025,9,1⟩ := by decide +kernel
end TaxLaw.RealLaw

import TaxLaw.ListedConditions
namespace TaxLaw.Lists
open Lean
/-- Each input represents a signed numerator over the same positive
    denominator. This keeps percentages and prorations exact. -/
structure Fraction where
  num : Int
  den : Nat
  deriving ToJson, Repr, DecidableEq

inductive Calculation where
  | lesser | greater | sum | excessIfAny | excess | product
  deriving ToJson, FromJson, Repr, DecidableEq

def amount (c : Calculation) (d : Nat) (parts : List Int) : Option Fraction :=
  if d = 0 then none else
  match c, parts with
  | .sum, x::y::xs => some ⟨x+y+xs.sum,d⟩
  | .lesser, [x,y] => some ⟨min x y,d⟩
  | .greater, [x,y] => some ⟨max x y,d⟩
  | .excessIfAny, [x,y] => some ⟨max (x-y) 0,d⟩
  | .excess, [x,y] => if x < y then none else some ⟨x-y,d⟩
  | .product, [x,y] => some ⟨x*y,d*d⟩
  | _, _ => none

-- Some uses of plain "excess" are modified by a neighboring loss
-- rule. A negative difference in this case requires further review.
inductive Specifies : Calculation → Nat → List Int → Fraction → Prop where
  | sum (p : 0 < d) : Specifies .sum d (x::y::xs) ⟨(x::y::xs).sum,d⟩
  | lesser (p : 0 < d) (a : z = x ∨ z = y) (b : z ≤ x ∧ z ≤ y) :
      Specifies .lesser d [x,y] ⟨z,d⟩
  | greater (p : 0 < d) (a : z = x ∨ z = y) (b : x ≤ z ∧ y ≤ z) :
      Specifies .greater d [x,y] ⟨z,d⟩
  | excessIfAny (p : 0 < d) (a : 0 ≤ z ∧ ((x ≤ y ∧ z = 0) ∨ (y < x ∧ z+y = x))) :
      Specifies .excessIfAny d [x,y] ⟨z,d⟩
  | excess (p : 0 < d) (a : 0 ≤ z ∧ z+y = x) : Specifies .excess d [x,y] ⟨z,d⟩
  | product (p : 0 < d) : Specifies .product d [x,y] ⟨x*y,d*d⟩

theorem specified (c : Calculation) (d : Nat) (parts : List Int) (r : Fraction) :
    amount c d parts = some r ↔ Specifies c d parts r := by
  constructor
  · intro h
    have n : d ≠ 0 := by intro hz; simp [amount,hz] at h
    have p : 0 < d := by omega
    simp only [amount,n,↓reduceIte] at h
    split at h
    · simp only [Option.some.injEq, Int.add_assoc] at h
      subst r
      simpa using (Specifies.sum p)
    · cases h; exact .lesser p (by omega) (by omega)
    · cases h; exact .greater p (by omega) (by omega)
    · cases h; exact .excessIfAny p (by omega)
    · split at h <;> cases h; exact .excess p (by omega)
    · cases h; exact .product p
    · contradiction
  · intro h
    cases h <;> simp [amount,show d ≠ 0 by omega] <;> omega

theorem denominator_valid (h : amount c d xs = some x) : 0 < x.den := by
  cases (specified ..).mp h <;> simp_all

theorem swapped (d : Nat) (p : 0 < d) (x y : Int) (h : x ≠ y) :
    amount .excessIfAny d [x,y] ≠ amount .excessIfAny d [y,x] := by
  simp [amount,show d ≠ 0 by omega]
  omega

open California (Date)
def chooseDay (earlier : Bool) : List Date → Option Date
  | [x,y] =>
    if !x.valid || !y.valid then none
    else if (if earlier then x.stamp ≤ y.stamp else y.stamp ≤ x.stamp) then some x else some y
  | _ => none

theorem date_order (e : Bool) (x y z : Date) (ok : chooseDay e [x,y] = some z) :
    x.valid ∧ y.valid ∧ (z = x ∨ z = y) ∧
      (if e then z.stamp ≤ x.stamp ∧ z.stamp ≤ y.stamp
            else x.stamp ≤ z.stamp ∧ y.stamp ≤ z.stamp) := by
  cases e <;> simp [chooseDay] at ok ⊢ <;> grind
end TaxLaw.Lists

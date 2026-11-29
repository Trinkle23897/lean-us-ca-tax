import TaxLaw.PaidTaxes
namespace TaxLaw.OptionalSales
open Lean
/-! 2025 IRS Schedule A instructions, pp. 13–18. Whole dollars.
    The highest income band and the last family column are open-ended. -/
def lower (i : Nat) : Nat :=
  if i = 0 then 0 else if i < 9 then 10000*(i+1)
  else if i < 14 then 100000+20000*(i-9) else 200000+25000*(i-14)

def band (y : Nat) : Nat :=
  if y < 100000 then y/10000-1
  else if y < 200000 then 9+(y-100000)/20000
  else min 18 (14+(y-200000)/25000)

theorem band_valid (y : Nat) : band y < 19 := by
  unfold band; split <;> (try split) <;> omega

theorem exactly_one_band (y i : Nat) (row : i < 19) :
    band y = i ↔ lower i ≤ y ∧ (i = 18 ∨ y < lower (i+1)) := by
  unfold lower band
  grind

inductive Method where | ratio | localTable | inclusive | noLocal
  deriving ToJson, Repr, DecidableEq
inductive Local where | A | B | C | D
  deriving ToJson, FromJson, Repr, DecidableEq

structure Row where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat
  more : Nat

-- k is the number of additional covered family members after the taxpayer.
def Row.dollars (r : Row) (k : Nat) : Nat :=
  match k with
  | 0 => r.one | 1 => r.two | 2 => r.three | 3 => r.four | 4 => r.five | _ => r.more

structure Table where
  rows : List Row
  full : rows.length = 19

structure StateTable where
  ratePPM : Nat
  method : Method
  data : Table

def amount (p : Table) (income additional : Nat) : Nat :=
  (p.rows[band income]'(by rw [p.full]; exact band_valid income)).dollars additional

theorem printed_cell (p : Table) (y i k : Nat) (r : Row) (hi : i < 19)
    (lo : lower i ≤ y) (past : i = 18 ∨ y < lower (i+1))
    (cell : p.rows[i]? = some r) : amount p y k = r.dollars k := by
  have b := (exactly_one_band y i hi).2 ⟨lo,past⟩
  have small : i < p.rows.length := by rw [p.full]; exact hi
  simp only [List.getElem?_eq_getElem small,Option.some.injEq] at cell
  simp only [amount,b,cell]

theorem six_or_more (p : Table) (y n : Nat) : amount p y (n+5) = amount p y 5 := by
  unfold amount Row.dollars
  split <;> first | rfl | omega
end TaxLaw.OptionalSales

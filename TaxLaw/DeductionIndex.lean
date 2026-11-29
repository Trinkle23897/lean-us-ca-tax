import TaxLaw.StateBandIndex
namespace TaxLaw.PriceIndex
open Lean
open TaxCode.Individual

-- §63(c)(7)(A), as amended by PL 119-21 §70102 for years
-- beginning after 2024. No extra growth is applied in 2025.
def basic (f : Filing) (single head : Nat) :=
  match f with
  | .mfj | .qss => 2 * single
  | .hoh => head
  | _ => single

-- Text of the substituted rule only. Does not turn a later dollar
-- estimate into an amount authorized on a separate year's return.
def substituted (year : Nat) (f : Filing) (newer chain2024 : Nat) : Option Nat :=
  if year < 2025 then none
  else if year = 2025 then some (basic f 15750 23625)
  else if chain2024 = 0 || newer = 0 then none
  else some (basic f (Taxable.indexed 15750 50 newer chain2024)
    (Taxable.indexed 23625 50 newer chain2024))

theorem transition (f : Filing) (y n d : Nat) (hn : n ≠ 0) (hd : d ≠ 0) :
    Rules.Clauses (2025 ≤ y) (2025 < y) none (some (B.basicStandard f).toNat)
      (some (basic f (15750 + (15750*(n-d)/(d*50))*50)
        (23625 + (23625*(n-d)/(d*50))*50))) (substituted y f n d) := by
  have basis : basic f 15750 23625 = (B.basicStandard f).toNat := by cases f <;> decide +kernel
  simp only [substituted,Taxable.indexed,Rules.Clauses]
  grind

theorem indexed_limits :
    federal 1987 500 50 = some B.dependentFloor.toNat ∧
    federal 1997 250 50 = some B.dependentAddOn.toNat ∧
    federal 1987 600 50 = some 1600 ∧ federal 1987 750 50 = some 2000 := by decide +kernel

theorem indexed_units (f : Filing) :
    federal 1987 (if f == .single || f == .hoh then 750 else 600) 50 =
      some (B.additionalUnit f).toNat ∧
    substituted 2025 f 0 0 = some (B.basicStandard f).toNat := by
  cases f <;> decide +kernel

theorem cross_index (baseYear : Nat) (h : 1987 ≤ baseYear ∧ baseYear < 2016) :
    relative baseYear = some ((chained 2024).sum * (allUrban 2016).sum,
      (allUrban baseYear).sum * (chained 2016).sum) := by
  have v := (coverage baseYear).mpr (by omega)
  unfold relative at v ⊢
  grind

theorem direct_index (baseYear : Nat) (h : 2016 ≤ baseYear ∧ baseYear ≤ 2024) :
    relative baseYear = some ((chained 2024).sum, (chained baseYear).sum) := by
  have v := (coverage baseYear).mpr (by omega)
  unfold relative at v ⊢
  grind

theorem dependent_worksheet (h : Household) (other : Nat) :
    let earned := h.wages + h.seIncome - A.halfSeTax h + other
    let raw := (federal 1987 500 50).bind fun a =>
      (federal 1997 250 50).map (fun b => max (a : Int) (earned+b))
    raw = some (Standard.dependentAmount h other) := by
  rw [indexed_limits.1,indexed_limits.2.1]
  rfl

theorem basic_in_california (h : Household) (spouse : Bool) (other : Nat) :
    let amounts := Definitions.annualAmounts 2025 5540 300
    let base := if California.narrow h.filing then amounts.1 else amounts.2
    California.standard h spouse other =
      if h.canBeClaimedAsDependent || spouse then min (base : Int) (Standard.dependentAmount h other)
      else (base : Int) := by
  rw [Definitions.indexed_2025.1]
  simp only [California.standard,Standard.dependentAmount]
  cases California.narrow h.filing <;> simp
end TaxLaw.PriceIndex

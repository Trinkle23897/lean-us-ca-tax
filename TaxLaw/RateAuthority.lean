import TaxLaw.AfterLoss
namespace TaxLaw.PersonalLaw
open Lean
open TaxCode.Individual Taxable

-- Dimension of the requested rule, not a choice of the cheaper table.
inductive TableRule where
  | originalAD | originalE | use1992or1993 | align15joint | preTCJA_i
  | firstYearUnindexed | deletedJ4 | blendSection15OnJ
  | individualJ | estateJ | maximumGainsJ | december15
  | requireChildElectionRegulations
  deriving DecidableEq, Repr, ToJson, FromJson

def current : TableRule → Bool
  | .individualJ | .estateJ | .maximumGainsJ | .december15 | .requireChildElectionRegulations => true
  | _ => false

theorem replacements (q : TableRule) : current q = false ↔
    q = .originalAD ∨ q = .originalE ∨ q = .use1992or1993 ∨ q = .align15joint ∨
    q = .preTCJA_i ∨ q = .firstYearUnindexed ∨ q = .deletedJ4 ∨ q = .blendSection15OnJ := by
  cases q <;> simp [current]

-- P.L. 119-21 §70101(c) starts after 2025, whereas §70102(c)
-- on §63 starts after 2024. Bracket endings through 12%
-- stay on base 2017 for 2025. No future tax amounts are certified.
def basePeriod (year ratePercentEnding : Nat) : Option Nat :=
  if year ≤ 2018 then none
  else some (if ratePercentEnding ≤ 12 && year > 2025 then 2016 else 2017)

theorem effective_years (y r : Nat) :
    Rules.Clauses (y ≥ 2019) (r ≤ 12 ∧ y > 2025) none (some 2017) (some 2016)
      (basePeriod y r) := by simp only [Rules.Clauses,basePeriod]; grind

def notice (effectiveYear : Nat) : Option California.Date :=
  if effectiveYear < 1994 then none else some ⟨effectiveYear-1,12,15⟩

theorem treasury_duties :
    current .december15 = true ∧ notice 2025 = some ⟨2024,12,15⟩ ∧
    current .requireChildElectionRegulations = true := by decide +kernel

-- Replacement of the third §1(c) bracket for §3402(q)(1).
def reference (gambling3402q1 : Bool) (ordinal : Nat) : Option Nat :=
  if ordinal = 0 then none else
    [10,12,22,24,32,35,37][(if gambling3402q1 && ordinal = 3 then 4 else ordinal)-1]?

theorem third_rate (b : Bool) :
    reference b 3 = some (if b then 24 else 22) ∧
    (∀ n, n ≠ 3 → reference b n = reference false n) := by
  constructor
  · cases b <;> decide +kernel
  · intro n h
    simp [reference,h]

-- CPI-U and C-CPI-U annual observations. Both endpoints count
-- exactly twelve months. The factor of 12 cancels in the ratios.
theorem annual_inputs (y : Nat) :
    (1987 ≤ y → y ≤ 2016 → (PriceIndex.allUrban y).length = 12) ∧
    (2016 ≤ y → y ≤ 2024 → (PriceIndex.chained y).length = 12) := by
  have h : (List.range 30).all (fun t => (PriceIndex.allUrban (1987+t)).length == 12) ∧
           (List.range 9).all (fun t => (PriceIndex.chained (2016+t)).length == 12) := by decide +kernel
  constructor
  · intro a b
    have z := List.all_eq_true.mp h.1 (y-1987) (by simp; omega)
    simpa [Nat.add_sub_of_le a] using z
  · intro a b
    have z := List.all_eq_true.mp h.2 (y-2016) (by simp; omega)
    simpa [Nat.add_sub_of_le a] using z

theorem ordinary_and_gains (f : Filing) (n d : Nat) :
    recompute n d (some f) =
      ((initial f).map fun x => indexed x (if f = .mfs ∨ f = .single then 25 else 50) n d) ++
      ((capitalStart f).map fun x => indexed x 50 n d) := by
  cases f <;> simp [recompute]

theorem schedule_base (f : Option Filing) (ending : Nat) :
    ((basePeriod 2025 ending).bind PriceIndex.relative).map (fun p => recompute p.1 p.2 f) =
      some (official f) := by
  have h : basePeriod 2025 ending = some 2017 := by simp [basePeriod]
  rw [h,Option.bind_some]
  exact PriceIndex.bracket_price f
end TaxLaw.PersonalLaw

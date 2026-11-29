import TaxLaw.EarnedLookup
import TaxLaw.MinimumIndex
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

-- Before rounding *the whole* threshold under §32(j)(2)(A),
-- adjust its two components with different base years.
def jointLimit (nominal : Nat) : Option Nat := do
  let (n,d) ← PriceIndex.relative 1995
  let (a,b) ← PriceIndex.relative 2008
  let num := nominal * max n d * b + 5000 * max a b * d
  let den := d*b
  return 10*((num + 5*den)/(10*den))

def derivedLimits (children : Nat) : Option (Nat × Nat × Nat) := do
  let base := if children == 0 then 5280 else 11610
  let earn := if children == 0 then 4220 else if children == 1 then 6330 else 8890
  return (← PriceIndex.nearest 1995 earn 10, ← PriceIndex.nearest 1995 base 10,
    ← jointLimit base)

theorem statutory_index (k : Nat) :
    let p := D.eicParams k
    derivedLimits k = some (p.eia.toNat,p.thrSingle.toNat,p.thrJoint.toNat) := by
  match k with
  | 0 | 1 | 2 => decide +kernel
  | n+3 =>
    change derivedLimits 3 = some (17880,23350,30470)
    decide +kernel

theorem rounded_after_addition :
    PriceIndex.nearest 1995 11610 10 = some 23350 ∧
    PriceIndex.nearest 2008 5000 10 = some 7110 ∧
    jointLimit 11610 = some (23350 + 7110 + 10) := by decide +kernel

theorem floor_credits :
    PriceIndex.federal 2020 10000 50 = some D.eicInvestmentLimit.toNat ∧
    PriceIndex.federal 2017 1400 100 = some D.actcPerChildCap.toNat := by decide +kernel

/-- §24(i)(2) does not index the amended $2,200 until AFTER 2025.
    Inputs for later years represent stipulated chained-index levels only. -/
def nominalChild (year cYear c2024 : Nat) : Option Nat :=
  if year < 2025 then none else if year = 2025 then some 2200
  else if cYear = 0 ∨ c2024 = 0 then none
  else some (Taxable.indexed 2200 100 cYear c2024)

theorem enhanced_base (n d : Nat) (y : Nat) (later : 2025 < y) (ok : n ≠ 0 ∧ d ≠ 0) :
    nominalChild 2025 n d = some D.ctcPerChild.toNat ∧
    nominalChild y n d = some (2200 + (2200*(n-d)/(100*d))*100) := by
  constructor
  · rfl
  · simp [nominalChild,Taxable.indexed,ok.1,ok.2,show ¬ y < 2025 by omega,
      show y ≠ 2025 by omega,Nat.mul_comm]

theorem bracket_width (lo hi : Int) (xs : List Row) (ok : fits lo hi xs)
    (r : Row) (hr : r ∈ xs) : 1 ≤ r.past-r.first ∧ r.past-r.first ≤ 50 := by
  induction xs generalizing lo with
  | nil => simp at hr
  | cons s ss ih =>
    simp only [fits,Bool.and_eq_true] at ok
    cases List.mem_cons.mp hr with
    | inl h =>
      subst r; have cellOk := ok.1.2
      simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at cellOk
      omega
    | inr h => exact ih _ ok.2 h

theorem every_published_bracket (r : Row) (hr : r ∈ printed.rows) :
    1 ≤ r.past-r.first ∧ r.past-r.first ≤ 50 :=
  bracket_width _ _ _ printed.verified r hr

structure CreditLevels where
  creditAndPhaseBp : Int × Int
  investmentLimit : Nat
  earnedThresholdThenSingleAndJoint : Nat × Nat × Nat
  maximumTablePayment : Int
  lastExclusiveSingleJoint : Int × Int
  refundableChildCap : Nat
  deriving Repr, ToJson, DecidableEq

def levels (k : Nat) : Except String CreditLevels := do
  let p := D.eicParams k
  let some limits := derivedLimits k | throw "Both CPI comparison bases required"
  let some invest := PriceIndex.federal 2020 10000 50 | throw "Investment cutoff"
  let some cap := PriceIndex.federal 2017 1400 100 | throw "ACTC cap"
  return ⟨(p.cp,p.pp),invest,limits,p.maxCredit,(p.coSingle,p.coJoint),cap⟩
end TaxLaw.FilingCredit

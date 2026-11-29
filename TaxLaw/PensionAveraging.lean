import TaxLaw.HistoricalPensionRates
namespace TaxLaw.RetirementLaw
open Lean
open Savings (rounded)
set_option maxRecDepth 100000

/-- Lines 13–16 of both forms. In tenths of a dollar, so the
    cap, reduction and lower bound can all be computed exactly. -/
def allowance10 (base : Nat) := min (5*base) 100000 - 2*(base-20000)

theorem minimum_distribution_allowance (b v : Nat) :
    some (allowance10 b) = some v ↔
      (b ≤ 20000 ∧ v = 5*b) ∨
      (20000 < b ∧ b < 70000 ∧ v+2*b = 140000) ∨
      (70000 ≤ b ∧ v = 0) := by
  simp only [Option.some.injEq,allowance10]; omega

/-- These are amounts for the aggregated ordinary-income computation
    AFTER the Part II allocation and any death exclusion. Gross up
    for all recipients first. The actuarial value is not taxable. -/
structure OrdinarySum where
  ordinaryAll : Nat
  actuarialAll : Nat
  federalEstateTaxAttributableToOrdinary : Nat
  shareNumerator : Nat
  shareDenominator : Nat
  deriving Repr, ToJson, FromJson

structure Average where
  allowanceTenths : Nat
  annuityThousandths : Nat
  adjustedTenThousandths : Nat
  annuityOffsetTenThousandths : Nat
  ordinaryTax : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def netAdjusted (ca : Bool) (x : OrdinarySum) :=
  let base := x.ordinaryAll+x.actuarialAll
  let after := 10000*base - 1000*allowance10 base
  if ca then after else after - 10000*x.federalEstateTaxAttributableToOrdinary

def annuityShare (x : OrdinarySum) :=
  if x.actuarialAll = 0 then 0 else rounded (1000*x.actuarialAll) (x.ordinaryAll+x.actuarialAll)

def portionToBackOut (x : OrdinarySum) :=
  10000*x.actuarialAll - allowance10 (x.ordinaryAll+x.actuarialAll) * annuityShare x

def average (ca : Bool) (x : OrdinarySum) : Option Average :=
  let full := netAdjusted ca x
  let offset := portionToBackOut x
  if x.shareNumerator = 0 || x.shareNumerator > x.shareDenominator ||
       (!ca && x.federalEstateTaxAttributableToOrdinary > x.ordinaryAll) then none
  else
    let allocated := (tenTax ca full - tenTax ca offset)*x.shareNumerator
    some ⟨allowance10 (x.ordinaryAll+x.actuarialAll),annuityShare x,full,offset,
           rounded allocated (10000000*x.shareDenominator)⟩

def Line29 (ca : Bool) (x : OrdinarySum) (a : Average) :=
  0 < x.shareNumerator ∧ x.shareNumerator ≤ x.shareDenominator ∧
    (ca ∨ x.federalEstateTaxAttributableToOrdinary ≤ x.ordinaryAll) ∧
    a.allowanceTenths = allowance10 (x.ordinaryAll+x.actuarialAll) ∧
    a.annuityThousandths = annuityShare x ∧ a.adjustedTenThousandths = netAdjusted ca x ∧
    a.annuityOffsetTenThousandths = 10000*x.actuarialAll-a.allowanceTenths*a.annuityThousandths ∧
    a.ordinaryTax = rounded
      ((printedRate (historical ca) a.adjustedTenThousandths -
        printedRate (historical ca) a.annuityOffsetTenThousandths).toNat * x.shareNumerator)
      (10000000*x.shareDenominator)

theorem subtract_annuity_before_sharing (ca : Bool) (x : OrdinarySum) (a : Average) :
    average ca x = some a ↔ Line29 ca x a := by
  have eq (m n : Nat) :
      (printedRate (historical ca) m - printedRate (historical ca) n).toNat =
      tenTax ca m - tenTax ca n := by
    rw [←all_incomes_use_printed_row,←all_incomes_use_printed_row]
    omega
  cases a
  simp [average,Line29,eq,portionToBackOut]
  grind

theorem no_ordinary_distribution (ca : Bool) (n : Nat) :
    ((average ca ⟨0,n,0,1,1⟩).map Average.ordinaryTax) = some 0 := by
  have ratio : n ≠ 0 → rounded (1000*n) n = 1000 := by
    intro h
    unfold rounded
    rw [Nat.add_comm,Nat.mul_comm 1000,Nat.add_mul_div_left _ _ (by omega)]
    rw [Nat.div_eq_of_lt (by omega : n/2 < n)]
  by_cases h : n = 0
  · subst n; simp [average,netAdjusted,portionToBackOut,allowance10,rounded]
  · simp only [average,netAdjusted,portionToBackOut,annuityShare,Nat.zero_add,ite_eq_right h,ratio h]
    rw [Nat.mul_comm (allowance10 n)]
    simp [rounded]

def sharedPayment : OrdinarySum := ⟨50000,12000,3500,2,5⟩
end TaxLaw.RetirementLaw

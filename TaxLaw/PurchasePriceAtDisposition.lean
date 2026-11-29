import TaxLaw.WhenSharesChangeHands
namespace TaxLaw.MinimumLaw
open Lean
open EmployeeStock (Lot LotIncome discount costCents purchaseSpread statutorySale
                    splitting coveredShares Plan Ownership)

def ordinaryPurchase (x : Lot) : Option LotIncome :=
  if coveredShares x then some (splitting x) else none

def SalaryAndCapital (x : Lot) (v : LotIncome) :=
  coveredShares x ∧ v.metStatutoryPeriodsOrException = statutorySale x ∧
  v.longTerm = decide ((ISO.afterMonths x.exerciseAndTransfer 12).stamp < x.sale.stamp) ∧
  v.noEmployer162Deduction = v.metStatutoryPeriodsOrException ∧
  v.compensationCents =
    (if v.metStatutoryPeriodsOrException then min (discount x) (x.armsLengthProceedsCents-costCents x)
     else purchaseSpread x) ∧
  v.adjustedBasisCents = costCents x + v.compensationCents ∧
  v.adjustedBasisCents + v.capitalCents = (x.armsLengthProceedsCents:Int)

theorem ordinary_sale_after_exercise (x : Lot) (v : LotIncome) :
    ordinaryPurchase x = some v ↔ SalaryAndCapital x v := by
  cases v
  cases h : statutorySale x <;>
    simp [ordinaryPurchase, SalaryAndCapital, splitting, EmployeeStock.qualifiedPay, h] <;> grind

/-- Vote and value are separate. The first component of each pair
    is vote, the second is value. Basis points are post-attribution
    shares of **each** employer, parent or subsidiary. -/
abbrev Interests := List (Ownership × Ownership)

def ownershipTest (xs : Interests) : Option (Bool × Bool) :=
  if xs.isEmpty then none else
  some (xs.any (fun r => EmployeeStock.attributed r.1 > 1000),
        xs.any (fun r => EmployeeStock.postGrant r.1 ≥ 500 || EmployeeStock.postGrant r.2 ≥ 500))

theorem attributed_limits (xs : Interests) (v : Bool × Bool) :
    ownershipTest xs = some v ↔ xs ≠ [] ∧
    (v.1 ↔ ∃ p ∈ xs, EmployeeStock.attributed p.1 > 1000) ∧
    (v.2 ↔ ∃ p ∈ xs, EmployeeStock.postGrant p.1 ≥ 500 ∨ EmployeeStock.postGrant p.2 ≥ 500) := by
  obtain ⟨a,b⟩ := v
  simp only [ownershipTest]
  by_cases empty : xs = []
  · simp [empty]
  have n : xs.isEmpty = false := by simp [empty]
  simp only [n, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
  rw [Bool.eq_iff_iff (b := a), Bool.eq_iff_iff (b := b)]
  simp [empty, iff_comm]

def exampleInterest (vote options : Nat) : Interests :=
  [(⟨vote,0,0,options⟩,⟨0,0,0,0⟩)]

def omission (x : EmployeeStock.Omitted) := EmployeeStock.permitted x

theorem employee_omissions (x : EmployeeStock.Omitted) (v : Bool) :
    some (omission x) = some v ↔ (v = false ↔
      24 ≤ x.employedMonths ∧ 1200 < x.usualWeeklyMinutes ∧
      5 < x.usualMonthsInCalendarYear ∧ x.highlyCompensated414q = false) := by
  cases v <;> simp [omission, EmployeeStock.permitted] <;> grind

/-- Within the limited lot model, a qualifying purchase from an
    approved plan can still produce compensation at sale. -/
def willowLot (early : Bool) (price : Nat) := (EmployeeStock.willow early price).lot
end TaxLaw.MinimumLaw

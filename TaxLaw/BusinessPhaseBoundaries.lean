import TaxLaw.DirectRTCSections
import TaxLaw.BusinessDeduction
namespace TaxLaw.ExpenseLaw
open Lean
open TaxCode.Individual (Filing)

structure Index199A where
  year : Nat
  filing : Filing
  netActiveQBI : Nat
  otherwiseAllowedA : Nat
  deriving Repr, ToJson, FromJson

/-- Sections 70105(a) and (b) of PL 119-21 begin after 2025.
    Thresholds from Rev. Proc. 2024-40 and 2025-32. This
    question concerns the changes only, not a 2026 return. -/
def limits199A (x : Index199A) : Option (Nat × Nat × Nat) := do
  let total ← QBI.minimum2026 x.year x.netActiveQBI x.otherwiseAllowedA
  if x.year=2025 then
    return ((TaxCode.Individual.B.qbiThreshold x.filing).toNat,
            (TaxCode.Individual.B.qbiRange x.filing).toNat, total)
  let base := match x.filing with | .mfj => 403500 | .mfs => 201775 | _ => 201750
  return (base, if x.filing == .mfj then 150000 else 75000, total)

def Boundaries199A (x : Index199A) (y : Nat × Nat × Nat) :=
  let upper := y.1+y.2.1
  (x.year=2025 ∧ y.2.2=x.otherwiseAllowedA ∧
    ((x.filing=.mfj ∧ y.1=394600 ∧ upper=494600) ∨
     (x.filing≠.mfj ∧ y.1=197300 ∧ upper=247300))) ∨
  (x.year=2026 ∧ ((x.netActiveQBI<1000 ∧ y.2.2=x.otherwiseAllowedA) ∨
    (1000≤x.netActiveQBI ∧ y.2.2=max 400 x.otherwiseAllowedA)) ∧
    ((x.filing=.mfj ∧ y.1=403500 ∧ upper=553500) ∨
     (x.filing=.mfs ∧ y.1=201775 ∧ upper=276775) ∨
     (x.filing≠.mfj ∧ x.filing≠.mfs ∧ y.1=201750 ∧ upper=276750)))

theorem actual_year_and_status (x : Index199A) (y : Nat × Nat × Nat) :
    limits199A x=some y ↔ Boundaries199A x y := by
  obtain ⟨a,b,c⟩ := y
  simp only [limits199A,QBI.minimum2026,Boundaries199A]
  by_cases h : x.year=2025
  · cases x.filing <;> simp [h,TaxCode.Individual.B.qbiRange,TaxCode.Individual.B.qbiThreshold] <;> omega
  by_cases k : x.year=2026
  · cases x.filing <;> simp [k] <;> grind
  simp [h,k]

def separate199A (year : Nat) := Index199A.mk year .mfs 1000 200
theorem moves_only_next_year :
    limits199A (separate199A 2025) = some (197300,50000,200) ∧
    limits199A (separate199A 2026) = some (201775,75000,400) ∧
    limits199A (separate199A 2027) = none := by decide +kernel
end TaxLaw.ExpenseLaw

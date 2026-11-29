import TaxLaw.SharesExercisedAfterDeath
namespace TaxLaw.MinimumLaw
open Lean
/-- One item or identified portion. The two tax inputs are assessments
    net of credits under §§2001/2101. The second excludes the net
    value of all income in respect of the decedent (IRD). -/
structure Allocation691 where
  grossValueAllItems : Nat
  deductibleClaimsOf691b : Nat
  estateTaxIncluding : Nat
  estateTaxWithoutNetValue : Nat
  grossIncomeThisYear : Nat
  portionPaidCreditedOrDistributableToBeneficiaries : Nat
  estateValueOfItemOrPortionRetained : Nat
  assessmentsAndAllocationsAttributableToThisDecedentVerified : Bool
  deriving Repr, ToJson, FromJson

def netValue691 (x : Allocation691) := x.grossValueAllItems - x.deductibleClaimsOf691b
def eligible691 (x : Allocation691) :=
  x.assessmentsAndAllocationsAttributableToThisDecedentVerified &&
  x.estateValueOfItemOrPortionRetained ≤ x.grossValueAllItems &&
  x.portionPaidCreditedOrDistributableToBeneficiaries ≤ x.grossIncomeThisYear &&
  (netValue691 x > 0 || x.estateTaxIncluding == x.estateTaxWithoutNetValue)

structure ShareOfTax where
  netValue : Nat
  attributableTax : Nat
  shareValue : Nat
  numerator : Nat
  denominator : Nat
  deriving Repr, ToJson, DecidableEq

def alloc691 (x : Allocation691) : Option ShareOfTax :=
  if eligible691 x then
    let tax := x.estateTaxIncluding - x.estateTaxWithoutNetValue
    let retained := x.grossIncomeThisYear - x.portionPaidCreditedOrDistributableToBeneficiaries
    let share := min retained x.estateValueOfItemOrPortionRetained
    some ⟨netValue691 x,tax,share,tax*share,max 1 x.grossValueAllItems⟩
  else none

def DeductionForInclusion (x : Allocation691) (v : ShareOfTax) :=
  eligible691 x ∧ v.netValue = x.grossValueAllItems - x.deductibleClaimsOf691b ∧
  v.attributableTax = x.estateTaxIncluding - x.estateTaxWithoutNetValue ∧
  v.shareValue = min (x.grossIncomeThisYear - x.portionPaidCreditedOrDistributableToBeneficiaries)
                      x.estateValueOfItemOrPortionRetained ∧
  v.numerator = v.attributableTax*v.shareValue ∧ v.denominator = max 1 x.grossValueAllItems

theorem gross_for_denominator (x : Allocation691) (v : ShareOfTax) :
    alloc691 x = some v ↔ DeductionForInclusion x v := by
  cases v
  simp [alloc691, DeductionForInclusion, netValue691]
  grind

theorem attributable_limit (x : Allocation691) (v : ShareOfTax)
    (h : DeductionForInclusion x v) :
    0 < v.denominator ∧ v.numerator ≤ v.attributableTax*v.denominator := by
  unfold DeductionForInclusion eligible691 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have le : v.shareValue ≤ v.denominator := by omega
  rw [h.2.2.2.2.1]
  exact ⟨by omega, Nat.mul_le_mul_left _ le⟩

/-- 26 CFR 1.421-2(c)(3)(ii). The numerator only includes the
    part taxed as compensation. No amount is distributed. -/
def exampleIRD : Allocation691 := ⟨30,0,10,0,15,0,30,true⟩
def exerciseDeduction (x : Allocation691) (sale : InheritedBasis) :=
  alloc691 {x with grossIncomeThisYear := sale.includedOnSale}
theorem proceeds_irrelevant (x : Allocation691) (s : InheritedBasis) (capitalGain : Int) :
    exerciseDeduction x {s with gain := capitalGain} = exerciseDeduction x s := rfl
theorem inherited_option_tax :
    (alloc691 exampleIRD).map (fun v => (v.numerator / v.denominator,v.numerator % v.denominator)) =
      some (5,0) := by decide +kernel
end TaxLaw.MinimumLaw

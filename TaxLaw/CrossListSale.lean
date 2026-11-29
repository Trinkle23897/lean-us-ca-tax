import TaxLaw.ClaimAssessment
import TaxLaw.Home
import TaxLaw.EligibleZone
namespace TaxLaw.JointCondition
open Lean
open Home
-- Whole-month test with the ownership of either spouse already
-- attributed to both. The same-use and prior-sales tests remain separate.
theorem house_cap (x : Home.Sale) (y : Occupant)
    (sp : x.spouse = some y) (allow : disallow x = false)
    (applies : preview coupleSale [(4,24 ≤ x.ownedInWindow),
      (5,residence x.head ≥ 24 && residence y ≥ 24),
      (6,x.head.sincePreviousExclusion ≥ 24 && y.sincePreviousExclusion ≥ 24)] = some .trueOnly) :
    limit false x = 500000 := by
  revert applies
  apply_list coupleSale
  intro h h1 h2 h3 h4
  apply joint_cap false x y sp allow <;> simp [full,requiredMonths] <;> grind

theorem reduced_sale (n : Nat) (p : Occupant) (applies : preview incompleteHome
      [(30,n < 24 || residence p < 24 || p.sincePreviousExclusion < 24),
       (33,p.reason != .none)] = some .trueOnly) :
    numerator false n p = min n (min (residence p) p.sincePreviousExclusion) ∧
    numerator false n p < 24 := by
  revert applies
  apply_list incompleteHome
  intro h
  unfold numerator full requiredMonths; grind

theorem nonresidential_rents (r : Bool) (qualified certified other : Nat)
    (someIncome : qualified+certified+other > 0) :
    preview rental [(24,!r),(25,2*(qualified+certified) ≥ qualified+certified+other)]
      = some .trueOnly ↔ Conditional.rentalTest (.building r qualified certified other) := by
  apply_list rental
  simp [Conditional.rentalTest,someIncome]; grind
end TaxLaw.JointCondition

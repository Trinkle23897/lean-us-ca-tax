import TaxLaw.TaxpayerTerms
import TaxLaw.PassiveItems
namespace TaxLaw.Conditional
open Lean
open Quoted Passive
set_option maxRecDepth 20000

theorem different_hours (p : Place) (y : Book) (a b : Profession)
    (rent : rental p.customerUse) :
    interpret (.implication realtyJoint) (some true) (given (meets a || meets b)) =
        determined (meets a || meets b) ∧
    ((divide (professional false true a b) p y).reclassifiedProfessionalLoss ↔
      (meets a ∨ meets b) ∧ participates p.efforts) ∧
    (divide (professional true true a b) p y).nonpassive = 0 := by
  refine ⟨consequences realtyJoint (by decide) _, ?_⟩
  simp [divide,professional,isPassive,rent]

theorem employer_hours (x : Profession) :
    interpret (.implication realtyEmployer) (some true) (given (decide (500 < x.eachIncludedEmployerOwnershipBps))) =
      implied (decide (500 < x.eachIncludedEmployerOwnershipBps)) ∧
    (500 < x.eachIncludedEmployerOwnershipBps →
       propertyService x = x.nonemployeeMaterialRealty + x.employedInMaterialRealty) ∧
    (x.eachIncludedEmployerOwnershipBps = 500 → propertyService x = x.nonemployeeMaterialRealty) := by
  refine ⟨consequences realtyEmployer (by decide) _,?_⟩
  unfold propertyService; grind

theorem close_rule (qual total : Nat) :
    interpret (.implication realtyClosely) (some true) (given (decide (total < 2*qual))) =
      implied (decide (total < 2*qual)) ∧
    (total < 2*qual → corporateRealty false true qual total) ∧
    corporateRealty true true qual total = false := by
  refine ⟨consequences realtyClosely (by decide) _,?_⟩
  simp [corporateRealty]

-- Aggregate attributions under §469(j)(2), including the
-- modification to §269A(b)(2), must be established upstream.
def service469 (per269aModified : Bool) (held total : Nat) :=
  per269aModified && 10*held > total

theorem service_exception (a : Bool) (held total excess : Nat) (net : Int) :
    interpret (.implication personalService) (some true) (given (decide (10*held > total))) =
      implied (!(decide (10*held > total))) ∧
    (10*held ≤ total →
      corporateLossUsed true (service469 a held total) net excess = min net.toNat excess) ∧
    (service469 a held total → corporateLossUsed true (service469 a held total) net excess = 0) := by
  refine ⟨consequences personalService (by decide) _,?_⟩
  unfold corporateLossUsed service469; grind
end TaxLaw.Conditional

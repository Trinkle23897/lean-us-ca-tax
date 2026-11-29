import TaxLaw.ReferenceSites
import TaxLaw.PercentageLinked
namespace TaxLaw.Priority
open Lean
open Quoted

open TaxCode.Individual OptionalSales

-- Internal limit before §164(b)(7)(B)(iii) and before halving for MFS.
-- 'exceptionAltersCurrentRule' asks whether the floor changes the number.
def rawSALT (f : Filing) (m : Int) : Int :=
  40000 - (Portion.rounded 30 100 (m - 500000 / denom f).toNat : Int)

theorem salt_priority (f : Filing) (m : Int) :
    let x := rawSALT f m
    interpret saltFloor (some true)
      (given saltFloorAt .exceptionAltersCurrentRule (decide (x < 10000))) =
      found (if x < 10000 then .useReferencedException else .noDisplacement) ∧
    (x < 10000 → B.saltCap f m = if f = .mfs then 5000 else 10000) ∧
    (x ≥ 10000 → B.saltCap f m = roundDollar x (denom f)) := by
  have c : B.saltCap f m = roundDollar (max 10000 (rawSALT f m)) (denom f) :=
    (Portion.reduced_salt f m).2
  refine ⟨?_,?_,?_⟩
  · simpa [saltFloor,Relation.issue,apply] using
      choose saltFloorAt .exceptFor true "clause (iii)" (decide (rawSALT f m < 10000)) (by decide)
  · intro h
    rw [c,show max 10000 (rawSALT f m) = 10000 by omega]
    cases f <;> decide
  · intro h
    rw [c,show max 10000 (rawSALT f m) = rawSALT f m by omega]

theorem before_sunset (x : Limits) (lo : 2025 ≤ x.yearBegins) (hi : x.yearBegins < 2030) :
    let face := 10*baseCap x.yearBegins - 3*max 0 (scale*modified x-stepThreshold x.yearBegins/denom x.status)
    interpret saltFloor (some true)
      (given saltFloorAt .exceptionAltersCurrentRule (decide (face < 100000*scale))) =
      found (if face < 100000*scale then .useReferencedException else .noDisplacement) ∧
    (face < 100000*scale ↔ exactLimit x > face) ∧
      (face < 100000*scale → exactLimit x = 100000*scale) := by
  intro face
  constructor
  · simpa [saltFloor,Relation.issue,apply] using
      choose saltFloorAt .exceptFor true "clause (iii)" (decide (face < 100000*scale)) (by decide)
  · have c : exactLimit x = max (100000*scale) face := by
      simp [exactLimit,face,reduction,lo,hi]
    omega
end TaxLaw.Priority

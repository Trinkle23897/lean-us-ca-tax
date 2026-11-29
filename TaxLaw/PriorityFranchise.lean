import TaxLaw.PriorityPte
import TaxLaw.CompanyFloor
import TaxLaw.SmallCorporation
import TaxLaw.OperatingRules
namespace TaxLaw.Priority
open Lean
open Quoted

open Franchise

theorem present_2025 (x : Corp.Activities) (a : Additional) (e : PassThrough.EntityElection)
    (d : Bool) (checked : nexus x a = some d) :
    let facts := {e with doingBusiness := d}
    interpret doing (some true) (given doingAt .satisfiesCitedDescription d) =
      found (.meetsCitedCriterion d) ∧
    (StateOwner.allowed false true facts ↔ d ∧ e.returnRequired ∧
      StateOwner.qualifyingEntity e ∧ e.timelyOriginalElection ∧ StateOwner.shortCents true e = 0) ∧
    ((PassThrough.elective facts).isSome → nexus x a = some true) := by
  have ok : PassThrough.entityEligible {e with doingBusiness := d} ↔
      d ∧ e.returnRequired ∧ StateOwner.qualifyingEntity e := by
    simp only [PassThrough.entityEligible,StateOwner.qualifyingEntity,Bool.and_eq_true]; grind
  refine ⟨choose doingAt .definedBy false "Section 23101" d (by decide),?_,?_⟩
  · simp [StateOwner.allowed,StateOwner.shortCents,StateOwner.requiredCents,ok]; grind
  · intro yes
    rw [checked,(ok.mp ((PassThrough.conditions _).mp yes).1).1]

theorem present_later (e : PassThrough.EntityElection) (first : Bool) :
    interpret doingNew (some true) (given doingNewAt .satisfiesCitedDescription e.doingBusiness) =
      found (.meetsCitedCriterion e.doingBusiness) ∧
    (StateOwner.allowed true first e ↔ e.doingBusiness ∧ e.returnRequired ∧
      StateOwner.qualifyingEntity e ∧ e.timelyOriginalElection) := by
  refine ⟨choose doingNewAt .definedBy false "Section 23101" _ (by decide),?_⟩
  simp [StateOwner.allowed,PassThrough.entityEligible,StateOwner.qualifyingEntity]; grind

theorem first_year (a : Corp.Activities) (d : Bool) (s : Special)
    (y : Corp.firstYear a) (e : !s.excludedFromFirstYearUnderF2) :
    interpret firstExclusion (some true) (given firstExclusionAt .conflictOnPoint true) =
      found .currentControlsOnConflict ∧ floor2025 a d s = 0 ∧
      a.reorganizedSolelyToAvoid = false := by
  refine ⟨choose firstExclusionAt .despite true "subdivision (a)" true (by decide),?_,?_⟩
  · simp [floor2025,y,e]
  · unfold Corp.firstYear at y; grind

theorem dissolution (a : Corp.Activities) (d : Bool) (s : Special)
    (closed : s.oldDomesticDissolutionBeforeYearNeverResumed) :
    interpret closure (some true) (given closureAt .conflictOnPoint true) =
      found .currentControlsOnConflict ∧ floor2025 a d s = 0 := by
  refine ⟨choose closureAt .despite true "subdivision (a)" true (by decide),?_⟩
  simp [floor2025,closed]

theorem limited_1999 (timing ok : Bool) (forecast actual : Nat) (y : timing)
    (good : ok) (low : forecast ≤ 1000000) :
    interpret new99 (some true) (given new99At .conflictOnPoint true) =
      found .currentControlsOnConflict ∧
    topUp1999 timing ok forecast actual = some (500,if actual ≤ 1000000 then 0 else 300) ∧
    topUp1999 false ok forecast actual = none := by
  refine ⟨choose new99At .despite true "subdivision (a)" true (by decide),?_⟩
  simp [topUp1999,y,good,low]; grind
end TaxLaw.Priority

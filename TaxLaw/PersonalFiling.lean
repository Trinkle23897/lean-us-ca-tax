import TaxLaw.MinimumIndex
namespace TaxLaw.PersonalLaw
open Lean
open TaxCode.Individual Taxable

theorem missing_war_year (q : Missing) :
    let formal := q.determination37USC556or5USC5566
    let zone := q.terminationUnder112.map (·+2)
    Rules.Clauses (q.vietnam = false) formal.isSome formal zone
      (some (min (formal.getD 0) (zone.getD (formal.getD 0)))) (missingYear q) := by
  cases q with
  | mk dec ending during =>
    cases dec <;> cases ending <;> cases during <;> simp [Rules.Clauses,missingYear]

def deathYear (q : Widow) := Sum.elim some missingYear q.deathOrMissing

-- §2(a) with the whole-year home and dependency determinations
-- supplied after the stated disregards and authorized absences.
theorem survivor_2025 (q : Widow) :
    survivor q = true ↔
    (deathYear q = some 2023 ∨ deathYear q = some 2024) ∧
    q.remarriedSince = false ∧ q.joint6013AvailableDisregardingA3 ∧
    q.sonDaughterOrStepWholeYearDependentIgnoring152b1b2d1BAnd151 ∧
    q.home.paid ≤ q.home.total ∧ q.home.total < 2*q.home.paid := by
  simp only [survivor,deathYear]
  cases Sum.elim some missingYear q.deathOrMissing <;> simp [Kin.qualifiesSurvivor,Kin.maintains]
  grind

theorem qualifying_person (p : HeadCandidate) :
    supportsHead p = true ↔
      p.homePaid.paid ≤ p.homePaid.total ∧ p.homePaid.total < 2*p.homePaid.paid ∧
      p.onlyDependentBy152d2HorMultipleSupport = false ∧
      ((p.togetherOverHalfYear ∧ p.qualifiedChildDisregard152e ∧ p.marriedAndExcludedBy152b2Or3 = false) ∨
       (p.togetherOverHalfYear ∨ p.ownParentWholeYearHome) ∧ p.otherDependentWith151) := by
  simp only [supportsHead,Kin.maintains]
  grind

theorem head_of_household (q : Filer) :
    (tests q).householdHead = true ↔
      q.filerNonresidentAlienDuringYear = false ∧
      (Definitions.marriedA q.marriage = false ∨ Definitions.apartB q.marriage ∨
         q.spouseNonresidentAlienDuringYear) ∧
      (tests q).surviving = false ∧ ∃ p ∈ q.candidates, supportsHead p = true := by
  simp [tests,and_assoc,or_assoc,List.any_eq_true]

-- A nonresident spouse alone does not cause the general unmarried
-- status under §7703(b). A nonresident filer needs §§871/877.
theorem status_limits (q : Filer) :
    ((tests q).unmarriedForPartI = true ↔
       Definitions.marriedA q.marriage = false ∨ Definitions.apartB q.marriage) ∧
    (tests q).alienNeeds871or877For1and55 = q.filerNonresidentAlienDuringYear ∧
    (q.filerNonresidentAlienDuringYear → (tests q).householdHead = false) ∧
    statuses.rule.run ⟨some true,q⟩ = SourceReading.Decision.effect (tests q,"Taxable income under §63") := by
  refine ⟨?_,rfl,?_,rfl⟩
  · simp [tests]
  · intro f
    simp [tests,f]

theorem surviving_in_state (x : Widow) :
    let s : SourceReading.Subject Widow := ⟨some true,x⟩
    stateSurviving.rule.run s = SourceReading.Decision.effect true ↔ survivor x = true := by
  change SourceReading.Decision.effect (survivor x) = .effect true ↔ _
  simp
end TaxLaw.PersonalLaw

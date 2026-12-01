import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMarriage
import TaxLaw.Procedure

namespace TaxLaw.CheckFederalSurvivor
open Lean StatutoryCheck

open California (Date)
open CheckFederalMarriage (Child Household)

-- The endpoint records actual continuation of the combat-zone
-- missing status. Prior years need not be calendar years.
inductive Death where
  | actual (day : Date)
  | missing6013f3In112Zone (continuedThrough : Date)
      (determination556or5566 termination112 : Option Date) (vietnam : Bool)
  deriving Repr, ToJson, FromJson

def validDeath : Death → Bool
  | .actual d => d.valid
  | .missing6013f3In112Zone d a b _ => d.valid && a.all Date.valid && b.all Date.valid

def eligibleDays (d : Death) : List Nat :=
  match d with
  | .actual a => [a.stamp]
  | .missing6013f3In112Zone last a b vietnam =>
    let endPlusTwo := (if vietnam then none else b).map (fun t => Procedure.months t 24)
    ((a.toList++endPlusTwo.toList).map Date.stamp).filter (· ≤ last.stamp)

def first (death : Death) := (eligibleDays death).min?

def recent (d : Death) (twoYearsAgo now : Date) :=
  (first d).any (fun k => twoYearsAgo.stamp ≤ k && k < now.stamp)

def immediatelyPrior (d : Death) (low upper : Date) : Prop :=
  (∃ k ∈ eligibleDays d, k < upper.stamp) ∧ ∀ j ∈ eligibleDays d, low.stamp ≤ j

theorem years_exact (d : Death) (low high : Date) :
    recent d low high = true ↔ immediatelyPrior d low high := by
  simp only [recent,first,immediatelyPrior]
  cases h : (eligibleDays d).min? with
  | none => simp [List.min?_eq_none_iff.mp h]
  | some m =>
    have hm := List.min?_eq_some_iff.mp h
    simp only [Option.any_some,Bool.and_eq_true,decide_eq_true_eq,← List.le_min?_iff h]
    grind

inductive DeathYears where
  | identical
  | sameOpeningDifferentEndsOnlyByDeath (fractional443a1 : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Survivor where
  earlierYearStart : Date
  spouse : Death
  marriedAgainBeforeClose : Bool
  eitherSpouseNonresidentAfterElectionsInDeathYear : Bool
  deathYearPeriods : DeathYears
  deriving Repr, ToJson, FromJson

def possible (w : Survivor) (start : Date) :=
  !w.marriedAgainBeforeClose && !w.eitherSpouseNonresidentAfterElectionsInDeathYear &&
    (w.deathYearPeriods == .identical || w.deathYearPeriods == .sameOpeningDifferentEndsOnlyByDeath false) &&
    recent w.spouse w.earlierYearStart start

def earlierMarriage (w : Survivor) (start : Date) : Prop :=
  immediatelyPrior w.spouse w.earlierYearStart start ∧
  w.eitherSpouseNonresidentAfterElectionsInDeathYear = false ∧
  (w.deathYearPeriods = .identical ∨ w.deathYearPeriods = .sameOpeningDifferentEndsOnlyByDeath false) ∧
  w.marriedAgainBeforeClose = false

theorem eligible_years (w : Survivor) (start : Date) : possible w start = true ↔ earlierMarriage w start := by
  simp [possible,earlierMarriage,years_exact]
  grind

-- Match the §7703 household list one for one. Use .other for
-- a candidate outside the §152(f)(1) definition of child.
structure Details where
  dependencyIgnoring152b1b2d1B : Bool
  qualifyingChildIgnoringRelease152e : Bool
  marriedAtClose : Bool
  failsJointOrCitizenshipTest : Bool
  dependsOnlyViaSharedHomeOrMultipleSupport : Bool
  deriving Repr, ToJson, FromJson

def ownChild (c : Child) :=
  [.byBirth,.step,.adopted,.lawfulPlacementForAdoption].contains c.relation

def survivesWith (h : Household) (m : Child × Details) :=
  ownChild m.1 && m.1.sharedPrincipalHomeDays == m.1.days h.firstDay h.lastDay &&
    m.2.dependencyIgnoring152b1b2d1B

def survivesUnder (h : Household) (c : Child) (d : Details) : Prop :=
  d.dependencyIgnoring152b1b2d1B = true ∧
    (c.relation = .byBirth ∨ c.relation = .step ∨ c.relation = .adopted ∨ c.relation = .lawfulPlacementForAdoption) ∧
    c.sharedPrincipalHomeDays = c.days h.firstDay h.lastDay

theorem full_year_child (h : Household) (m : Child × Details) :
    survivesWith h m = true ↔ survivesUnder h m.1 m.2 := by
  simp [ownChild,survivesWith,survivesUnder]
  grind

def headWith (h : Household) (m : Child × Details) :=
  let (c,d) := m
  let qc := d.qualifyingChildIgnoringRelease152e && !(d.marriedAtClose && d.failsJointOrCitizenshipTest)
  let dependent := c.dependentClass == CheckFederalMarriage.Dependency.qualifyingRelative || c.dependentClass == CheckFederalMarriage.Dependency.qualifyingChild
  2*c.sharedPrincipalHomeDays > c.days h.firstDay h.lastDay &&
    !d.dependsOnlyViaSharedHomeOrMultipleSupport && (qc || dependent)

def headUnder (h : Household) (c : Child) (d : Details) : Prop :=
  ((d.qualifyingChildIgnoringRelease152e = true ∧
    (d.failsJointOrCitizenshipTest = false ∨ d.marriedAtClose = false)) ∨
   c.dependentClass = .qualifyingChild ∨ c.dependentClass = .qualifyingRelative) ∧
    d.dependsOnlyViaSharedHomeOrMultipleSupport = false ∧
    c.sharedPrincipalHomeDays > c.days h.firstDay h.lastDay - c.sharedPrincipalHomeDays

theorem more_than_half (h : Household) (m : Child × Details) :
    headWith h m = true ↔ headUnder h m.1 m.2 := by
  cases m
  simp [headWith,headUnder]
  grind

theorem two_combat_dates :
    first (.missing6013f3In112Zone ⟨2025,5,1⟩ (some ⟨2024,2,3⟩) (some ⟨2021,9,3⟩) false) = some 20230903 ∧
    first (.missing6013f3In112Zone ⟨2025,5,1⟩ (some ⟨2024,2,3⟩) (some ⟨2021,9,3⟩) true) = some 20240203 ∧
    first (.missing6013f3In112Zone ⟨2023,5,1⟩ (some ⟨2024,2,3⟩) (some ⟨2021,9,3⟩) false) = none := by
  decide +kernel

end TaxLaw.CheckFederalSurvivor

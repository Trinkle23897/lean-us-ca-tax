import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalSurvivor
import TaxLaw.CheckFederalSenior

namespace TaxLaw.CheckFederalStatus
open Lean StatutoryCheck

open TaxCode.Individual (Filing)
open CheckFederalSurvivor
open CheckFederalMarriage (Child Household)

-- Cover a mother or father whose principal residence the taxpayer
-- supports, including a separate residence or a residence for care.
structure ParentHome where
  principalHomeDays : Nat
  parentDeath : Option California.Date
  ownExpensesCents : Nat
  othersExpensesCents : Nat
  dependentUnder151 : Bool
  onlyByMultipleSupport : Bool
  deriving Repr, ToJson, FromJson

def parentDays (h : Household) (p : ParentHome) :=
  civilDay (p.parentDeath.getD h.lastDay) - civilDay h.firstDay + 1

def parentOK (h : Household) (p : ParentHome) :=
  p.principalHomeDays ≤ parentDays h p &&
    p.parentDeath.all (fun d => d.valid && h.firstDay.stamp ≤ d.stamp && d.stamp ≤ h.lastDay.stamp)

def supports (h : Household) (p : ParentHome) :=
  p.dependentUnder151 && !p.onlyByMultipleSupport && p.principalHomeDays == parentDays h p &&
    p.ownExpensesCents > p.othersExpensesCents

def maintained (h : Household) (p : ParentHome) : Prop :=
  p.principalHomeDays = parentDays h p ∧ p.dependentUnder151 = true ∧
    2*p.ownExpensesCents > p.ownExpensesCents + p.othersExpensesCents ∧ p.onlyByMultipleSupport = false

theorem parent_home (h : Household) (p : ParentHome) : supports h p = true ↔ maintained h p := by
  simp [supports,maintained]
  grind

structure Facts where
  household : Household
  memberDetails : List Details
  survivor : Option Survivor
  parents : List ParentHome
  taxpayerNonresidentDuringYear : Bool
  spouseNonresidentDuringYear : Bool
  deriving Repr, ToJson, FromJson

def pairs (x : Facts) := x.household.children.zip x.memberDetails

def valid (x : Facts) :=
  let h := x.household
  CheckFederalMarriage.datesOK h && h.children.length == x.memberDetails.length &&
    (pairs x).all (fun m =>
      !(m.2.failsJointOrCitizenshipTest &&
        (m.1.dependentClass == .qualifyingChild || m.1.dependentClass == .qualifyingRelative))) &&
    x.survivor.all (fun w => w.earlierYearStart.valid && w.earlierYearStart.stamp < h.firstDay.stamp &&
      validDeath w.spouse && match w.spouse with
      | .actual d => d.stamp ≥ h.firstDay.stamp || h.unionAtMeasurement != .marriage || w.marriedAgainBeforeClose
      | .missing6013f3In112Zone .. => true) &&
    x.parents.all (parentOK h) &&
    (h.unionAtMeasurement != .marriage || h.separateReturn ||
      !(x.taxpayerNonresidentDuringYear || x.spouseNonresidentDuringYear))

def keptHome (h : Household) :=
  h.maintainedAsTaxpayerHome && h.costsPaidByTaxpayerCents > h.costsPaidByOthersCents

def halfCost (h : Household) : Prop :=
  2*h.costsPaidByTaxpayerCents > h.costsPaidByTaxpayerCents + h.costsPaidByOthersCents ∧
    h.maintainedAsTaxpayerHome = true

theorem home_exact (h : Household) : keptHome h = true ↔ halfCost h := by
  simp [keptHome,halfCost]
  grind

def survivor (x : Facts) :=
  keptHome x.household && x.survivor.any (fun w => possible w x.household.firstDay) &&
    (pairs x).any (survivesWith x.household)

def underA (x : Facts) : Prop :=
  (∃ w, x.survivor = some w ∧ earlierMarriage w x.household.firstDay) ∧
    halfCost x.household ∧ ∃ m ∈ pairs x, survivesUnder x.household m.1 m.2

theorem two_year_status (x : Facts) : survivor x = true ↔ underA x := by
  simp only [survivor,underA,Bool.and_eq_true,home_exact,List.any_eq_true,full_year_child]
  cases x.survivor <;> simp [eligible_years,and_assoc,and_left_comm]

def unmarried (x : Facts) :=
  x.household.unionAtMeasurement != .marriage || CheckFederalMarriage.livedApart x.household

def partI (x : Facts) : Prop :=
  x.household.unionAtMeasurement ≠ .marriage ∨ CheckFederalMarriage.conditionsB x.household

theorem unmarried_exact (x : Facts) : unmarried x = true ↔ partI x := by
  simp [unmarried,partI,CheckFederalMarriage.apart_exact]

def head (x : Facts) :=
  !x.taxpayerNonresidentDuringYear && !survivor x &&
    (unmarried x || x.spouseNonresidentDuringYear) &&
    ((keptHome x.household && (pairs x).any (headWith x.household)) || x.parents.any (supports x.household))

def underB (x : Facts) : Prop :=
  ((∃ p ∈ x.parents, maintained x.household p) ∨
   (halfCost x.household ∧ ∃ m ∈ pairs x, headUnder x.household m.1 m.2)) ∧
   (partI x ∨ x.spouseNonresidentDuringYear = true) ∧
   ¬underA x ∧ x.taxpayerNonresidentDuringYear = false

theorem household_status (x : Facts) : head x = true ↔ underB x := by
  simp [head,underB,home_exact,more_than_half,parent_home,← unmarried_exact,← two_year_status]
  grind

structure Status where
  filing : Filing
  unmarriedForPartI : Bool
  needs871or877ForNonresidentPeriod : Bool
  deriving Repr, DecidableEq, ToJson

def choose (x : Facts) : Status :=
  let alone := unmarried x
  let code := if survivor x then Filing.qss else if head x then .hoh
    else if alone then .single else if x.household.separateReturn then .mfs else .mfj
  ⟨code,alone,x.taxpayerNonresidentDuringYear⟩

noncomputable def classified (x : Facts) : Status := by
  classical
  let k := if x.household.separateReturn then Filing.mfs else .mfj
  let usual := if partI x then Filing.single else k
  exact ⟨if underB x then .hoh else if underA x then .qss else usual,
    decide (partI x),x.taxpayerNonresidentDuringYear⟩

theorem no_overlap (x : Facts) (a : survivor x = true) : head x = false := by
  simp [head,a]

theorem filing_categories (x : Facts) : choose x = classified x := by
  classical
  simp only [choose,classified,← unmarried_exact,← two_year_status,← household_status]
  have := no_overlap x
  cases unmarried x <;> simp <;> grind

def missing := "Reconcile year, union, dependency, residence and member counts under sections 2 and 7703"

def run (x : Facts) : Outcome Status :=
  if valid x then .ordinary (choose x) else .needs missing

def law (x : Facts) (y : Outcome Status) : Prop :=
  (valid x = false ∧ y = .needs missing) ∨ (valid x = true ∧ y = .ordinary (classified x))

theorem agrees (x : Facts) (y : Outcome Status) : run x = y ↔ law x y := by
  simp only [run,law,filing_categories]
  grind

def mother : Facts :=
  ⟨CheckFederalMarriage.released,[⟨false,true,false,false,false⟩],none,[],false,false⟩

def widowed : Facts :=
  let h := {mother.household with
    unionAtMeasurement := .noMarriage,
    children := [⟨.step,.neither,365,none,none⟩]}
  ⟨h,[⟨true,false,true,true,false⟩],
    some ⟨⟨2023,1,1⟩,.actual ⟨2023,1,1⟩,false,false,.sameOpeningDifferentEndsOnlyByDeath false⟩,
    [],false,false⟩

theorem widowed_and_released :
    run mother = .ordinary ⟨.hoh,true,false⟩ ∧
    run widowed = .ordinary ⟨.qss,true,false⟩ ∧
    run {mother with taxpayerNonresidentDuringYear := true} = .ordinary ⟨.single,true,true⟩ ∧
    run {widowed with survivor := none, parents := [⟨365,none,51,50,true,false⟩]} =
      .ordinary ⟨.hoh,true,false⟩ := by decide +kernel

def statuses := rule law run agrees widowed

-- Pub. 501, Table 4. An unmarried qualifying child can confer
-- HOH status even when §152(b)(3) prevents a dependency claim.
def nondependentChild (marriedChild : Bool) : Facts :=
  let h := {mother.household with
    unionAtMeasurement := .noMarriage, children := [⟨.byBirth,.neither,200,none,none⟩]}
  ⟨h,[⟨false,true,marriedChild,true,false⟩],none,[],false,false⟩

theorem unmarried_child_nationality :
    run (nondependentChild false) = .ordinary ⟨.hoh,true,false⟩ ∧
    run (nondependentChild true) = .ordinary ⟨.single,true,false⟩ := by decide +kernel

theorem half_of_time_alive :
    let r := nondependentChild false
    let h := {r.household with children := [⟨.byBirth,.neither,100,some ⟨2025,7,1⟩,none⟩]}
    run {r with household := h} = .ordinary ⟨.hoh,true,false⟩ := by decide +kernel

end TaxLaw.CheckFederalStatus

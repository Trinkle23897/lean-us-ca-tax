import TaxLaw.ChoosingMinimumLaw
import TaxLaw.PriorMatching
namespace TaxLaw.MinimumLaw
open Lean
open Minimum (pct USD State excess2024 ordinary2024)
open TaxCode.Individual (Filing)

structure YearOfExercise where
  marriedJoint : Bool
  salary2024 : Nat
  shares : ISO.Exercise
  sameFilersBothYearsFullYearResidentsWagesAndISOStandardDeductions : Bool
  noOtherCarryOrSpecialCreditsAndShareBasisVerified : Bool
  deriving Repr, ToJson, FromJson

def filed (x : YearOfExercise) : Filing := if x.marriedJoint then .mfj else .single
def cost (s : ISO.Exercise) := s.grant.strike + s.optionCostPerShare
def bargain (s : ISO.Exercise) := s.shares * (s.valueAtExercise - cost s)
def deduction24 (ca : Bool) (x : YearOfExercise) :=
  (if ca then 5540 else 14600) * (if x.marriedJoint then 2 else 1)
def base24 (ca : Bool) (x : YearOfExercise) := x.salary2024 - deduction24 ca x
def regular24 (ca : Bool) (x : YearOfExercise) :=
  Assess.ordinary24 ca (filed x) (base24 ca x)

def supporting (x : YearOfExercise) :=
  let s := x.shares
  x.sameFilersBothYearsFullYearResidentsWagesAndISOStandardDeductions &&
  x.noOtherCarryOrSpecialCreditsAndShareBasisVerified &&
  x.salary2024 ≥ deduction24 false x &&
  s.exercised.year == 2024 && s.rightsFree.any (fun v => v.day == s.exercised) &&
  s.filed83b.isNone && cost s ≤ s.valueAtExercise && (ISO.calculate s).toOption.isSome

theorem federal_table_or_schedule (x : YearOfExercise) :
    let ti := base24 false x
    let f := filed x
    if ti < 100000 then (Printed.entry f ti Assess.irs24.lines).map Int.toNat = some (regular24 false x)
    else regular24 false x = (Elections.historicalCents .base24 f ti + 50)/100 := by
  simp only
  split
  · exact (Assess.both_tax_tables _ .single _ 1 ‹_› (by decide)).1
  · simp [regular24, Assess.ordinary24, ‹¬_›]

theorem state_table_or_schedule (x : YearOfExercise) (h : supporting x) :
    let ti := base24 true x
    let f := filed x
    if ti ≤ 100000 then (Printed.entry f ti Assess.ftb24.lines).map Int.toNat = some (regular24 true x)
    else regular24 true x = (California.schedule (Assess.posted24 f) ti).toNat := by
  have pos : 1 ≤ base24 true x := by
    simp only [supporting,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [base24, deduction24, ↓reduceIte, Bool.false_eq_true] at *
    split at h <;> split <;> omega
  simp only
  split
  · exact (Assess.both_tax_tables .single _ 0 _ (by decide) ⟨pos,‹_›⟩).2
  · exact ((Assess.prior_schedules _ _ (by omega)).1).trans (by rw [Assess.printed24])

def minimum24 (ca : Bool) (x : YearOfExercise) (includeSpread : Bool) :=
  let b := x.salary2024 + if includeSpread then bargain x.shares else 0
  let te := excess2024 ca (filed x) b none
  if ca then pct te 7 else ordinary2024 (filed x) te

def opened (ca : Bool) (x : YearOfExercise) :=
  Minimum.openAccount (ruleFor ca false) (minimum24 ca x true - regular24 ca x)
                      (minimum24 ca x false - regular24 ca x) 0 0

/-- The two worksheets have no independent input for AMT imposed
    or for the minimum tax credit carried into the new year. -/
def usWorksheet (x : YearOfExercise) : USD :=
  let d := deduction24 false x
  ⟨(x.salary2024:Int)-d, d, 0, none, 0, 0, minimum24 false x true, regular24 false x, 0, 0⟩
def stateWorksheet (x : YearOfExercise) : State :=
  let d := deduction24 true x
  ⟨(x.salary2024:Int)-d, d, 0, none, minimum24 true x true, regular24 true x, 0, 0⟩

theorem tax_with_and_without_spread (x : YearOfExercise) :
    Minimum.usFor2025 (filed x) (usWorksheet x) = opened false x ∧
    Minimum.caFor2025 (filed x) (stateWorksheet x) = opened true x := by
  have zero : ordinary2024 (filed x) 0 = 0 := by
    unfold filed
    split <;> decide +kernel
  simp [Minimum.usFor2025,Minimum.caFor2025,usWorksheet,stateWorksheet,opened,ruleFor,minimum24,zero]

def exerciseCredit (ca : Bool) (x : YearOfExercise) : Option Minimum.Account :=
  if supporting x then some (opened ca x) else none

def ExerciseDiff (ca : Bool) (x : YearOfExercise) (v : Minimum.Account) :=
  supporting x ∧ v.imposed = minimum24 ca x true - regular24 ca x ∧
  v.exclusionOnly = minimum24 ca x false - regular24 ca x ∧
  v.adjustedNet = (v.imposed:Int) - v.exclusionOnly ∧
  v.beforeFloor = v.adjustedNet ∧ v.available = v.imposed - v.exclusionOnly

theorem isolated_deferral (ca : Bool) (x : YearOfExercise) (v : Minimum.Account) :
    exerciseCredit ca x = some v ↔ ExerciseDiff ca x v := by
  have f (yes st : Bool) (t h : Nat) :
      (if yes then some (Minimum.openAccount (ruleFor st false) t h 0 0) else none) = some v ↔
      yes ∧ v.imposed=t ∧ v.exclusionOnly=h ∧ v.adjustedNet=(v.imposed:Int)-v.exclusionOnly ∧
      v.beforeFloor=v.adjustedNet ∧ v.available=v.imposed-v.exclusionOnly := by
    cases v
    cases st <;> simp [Minimum.openAccount,ruleFor,Minimum.adjusted] <;> grind
  exact f _ _ _ _

def marchSale (day n : Nat) : YearOfExercise :=
  ⟨false,140000,{(Cases.exercise 2024 100 400 1000) with
    sales2025 := if n=0 then [] else [⟨⟨2025,3,day⟩,n,n*280⟩]},true,true⟩
end TaxLaw.MinimumLaw

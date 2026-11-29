import TaxLaw.DisqualifiedBenefits
namespace TaxLaw.RetirementLaw
open Lean
/-- §4977. All lines in this annual computation belong to one
    employer (including §414(b),(c),(m) employees). Each contains
    covered compensation and §132(a)(1),(2) benefits, already
    computed after applying the common-line rule where relevant. -/
structure DiscountLine where
  usEmploymentOrRegulatoryException : Bool
  taxableWagesDollars : Nat
  excludedNoCostOrDiscountDollars : Nat
  deriving Repr, ToJson, FromJson

structure DiscountPolicy where
  firstEffectiveYear : Option Nat
  firstRevocationYear : Option Nat
  continuouslyEligibleSince1984 : Bool
  targetBusinessExistedJan11984 : Bool
  usingFor132h : Bool
  subjectEmploymentForTargetEmployee : Bool
  singleEmployerGroup : List DiscountLine
  correctAggregationAndExclusions : Bool
  deriving Repr, ToJson, FromJson

def discountActive (x : DiscountPolicy) :=
  x.firstEffectiveYear.any (· ≤ 2025) && x.firstRevocationYear.all (· > 2025)

def forLines (x : DiscountPolicy) (proj : DiscountLine → Nat) :=
  ((x.singleEmployerGroup.filter (·.usEmploymentOrRegulatoryException)).map proj).sum

def employeeFringe (x : DiscountPolicy) : Option (Bool × Nat) :=
  if !x.correctAggregationAndExclusions then none else
    some (EmployeePlan.fringe (discountActive x) x.usingFor132h x.continuouslyEligibleSince1984
        (x.targetBusinessExistedJan11984 && x.subjectEmploymentForTargetEmployee)
        (forLines x DiscountLine.taxableWagesDollars) (forLines x DiscountLine.excludedNoCostOrDiscountDollars))

def ElectionSurvives (q : DiscountPolicy) :=
  (∃ y, q.firstEffectiveYear=some y ∧ y≤2025) ∧ ¬∃ y, q.firstRevocationYear=some y ∧ y≤2025

def FringeEffect (q : DiscountPolicy) (v : Bool × Nat) :=
  let pay := forLines q DiscountLine.taxableWagesDollars
  let value := forLines q DiscountLine.excludedNoCostOrDiscountDollars
  let over := 100*value-pay
  q.correctAggregationAndExclusions ∧
    (v.1 ↔ ElectionSurvives q ∧ q.subjectEmploymentForTargetEmployee ∧
       q.continuouslyEligibleSince1984 ∧ q.targetBusinessExistedJan11984 ∧ ¬q.usingFor132h) ∧
    (¬ElectionSurvives q → v.2=0) ∧
    (ElectionSurvives q → 10*v.2 ≤ 3*over+5 ∧ 3*over < 10*v.2+5)

theorem common_business_and_group_excise (q : DiscountPolicy) (v : Bool × Nat) :
    employeeFringe q = some v ↔ FringeEffect q v := by
  have elected : discountActive q ↔ ElectionSurvives q := by
    cases a:q.firstEffectiveYear <;> cases b:q.firstRevocationYear <;>
      simp [discountActive,ElectionSurvives,a,b] <;> grind
  have roundCents (over n : Nat) : (over*3+5)/10=n ↔ 10*n ≤ 3*over+5 ∧ 3*over < 10*n+5 := by omega
  cases v
  cases h:discountActive q <;> simp [employeeFringe,EmployeePlan.fringe,FringeEffect,←elected,h,roundCents] <;> grind

theorem excluded_foreign_line (p : DiscountPolicy) (l : DiscountLine)
    (h : ¬l.usEmploymentOrRegulatoryException) :
    employeeFringe {p with singleEmployerGroup := l::p.singleEmployerGroup} = employeeFringe p := by
  simp [employeeFringe,discountActive,forLines,h]

def historicDiscount (revoked : Bool) : DiscountPolicy :=
  ⟨some 1987, if revoked then some 2025 else none,true,true,false,true,
    [⟨true,100000,1200⟩,⟨true,210000,2200⟩,⟨false,340000,6100⟩],true⟩
end TaxLaw.RetirementLaw

import TaxLaw.PurchasePriceAtDisposition
namespace TaxLaw.MinimumLaw
open Lean
open California (Date)

inductive Successor where
  | estate | inherited | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure InheritedExercise where
  optionKind : StockKind
  successor : Successor
  death : Date
  exercised : Date
  lastContinuouslyEligibleDay : Date
  disabled22e3 : Bool
  grantStillValidOtherOptionAndEmploymentFactsResolved : Bool
  paid : Nat
  deriving Repr, ToJson, FromJson

/-- 26 CFR 1.421-2(c)(1). Test the decedent's employment at
    death. An authorized successor can exercise the still-valid
    option even more than three months after death. -/
def succeeded (x : InheritedExercise) :=
  x.successor != .other && x.grantStillValidOtherOptionAndEmploymentFactsResolved &&
  x.death.valid && x.exercised.valid && x.lastContinuouslyEligibleDay.valid &&
  x.lastContinuouslyEligibleDay.stamp ≤ x.death.stamp && x.death.stamp < x.exercised.stamp &&
  ISO.employment true x.lastContinuouslyEligibleDay x.death
    (x.optionKind == .incentive && x.disabled22e3)

def exerciseAfterDeath (x : InheritedExercise) : Option (EmployeeEffect × Bool) :=
  if succeeded x then
    some (.stockTransfer 0 0 x.paid, x.successor == .estate && x.optionKind == .purchase)
  else none

theorem transfers_by_estate (x : InheritedExercise) (v : EmployeeEffect × Bool) :
    exerciseAfterDeath x = some v ↔ succeeded x ∧ v.1 = .stockTransfer 0 0 x.paid ∧
      (v.2 ↔ x.successor = .estate ∧ x.optionKind = .purchase) := by
  obtain ⟨z,b⟩ := v
  cases b <;> simp [exerciseAfterDeath] <;> grind

structure BasisInputs where
  kind : StockKind
  grantFMV : Nat
  fixedExercisePrice : Nat
  deathFMV : Nat
  optionBasisPerShare : Nat
  estateSaleFMV : Nat
  successorExerciseAndBasisRulesVerified : Bool
  deriving Repr, ToJson, FromJson

structure InheritedBasis where
  atDeathIfExercised : Nat
  includedOnSale : Nat
  reduction : Nat
  increase : Nat
  basis : Nat
  gain : Int
  deriving Repr, ToJson, DecidableEq

/-- Fixed exercise price, one share, in cents. No exercise
    by the employee, and an arm's length sale after death. -/
def toCompensation (s : BasisInputs) (market : Nat) :=
  if s.kind = .purchase then min (s.grantFMV-s.fixedExercisePrice) (market-s.fixedExercisePrice)
  else 0

def inheritBasis (s : BasisInputs) : Option InheritedBasis :=
  let old := toCompensation s s.deathFMV
  let now := toCompensation s s.estateSaleFMV
  let sub := old - now
  let add := now - s.optionBasisPerShare
  let start := s.fixedExercisePrice + s.optionBasisPerShare
  if !s.successorExerciseAndBasisRulesVerified || start < sub then none
  else
    let adjusted := start - sub + add
    some ⟨old, now, sub, add, adjusted, (s.estateSaleFMV:Int) - adjusted⟩

def FinalBasis (s : BasisInputs) (v : InheritedBasis) :=
  s.successorExerciseAndBasisRulesVerified ∧
  v.atDeathIfExercised = toCompensation s s.deathFMV ∧
  v.includedOnSale = toCompensation s s.estateSaleFMV ∧
  v.reduction = v.atDeathIfExercised - v.includedOnSale ∧
  v.increase = v.includedOnSale - s.optionBasisPerShare ∧
  v.reduction ≤ s.fixedExercisePrice + s.optionBasisPerShare ∧
  v.basis + v.reduction = s.fixedExercisePrice + max s.optionBasisPerShare v.includedOnSale ∧
  (v.basis:Int) + v.gain = s.estateSaleFMV

theorem both_basis_adjustments (s : BasisInputs) (v : InheritedBasis) :
    inheritBasis s = some v ↔ FinalBasis s v := by
  cases v
  simp only [inheritBasis, FinalBasis]
  grind

def successorExample (who : Successor) : InheritedExercise :=
  ⟨.purchase,who,⟨2024,10,1⟩,⟨2025,6,20⟩,⟨2024,9,25⟩,false,true,8500⟩
def estateLot (death option sale : Nat) : BasisInputs :=
  ⟨.purchase,10000,8500,100*death,100*option,100*sale,true⟩

theorem four_regulation_examples :
    let summary := fun x => (inheritBasis x).map fun y => (y.includedOnSale,y.basis,y.gain)
    summary (estateLot 110 35 120) = some (1500,12000,0) ∧
    summary (estateLot 110 35 90) = some (500,11000,-2000) ∧
    summary (estateLot 90 5 120) = some (1500,10000,2000) ∧
    summary (estateLot 98 5 92) = some (700,8600,600) := by decide +kernel
end TaxLaw.MinimumLaw

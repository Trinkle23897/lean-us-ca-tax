import TaxLaw.SourceReading

namespace TaxLaw.Machine
open Lean SourceReading

/-- Limit for *all* eligible 2025 purchases, computed before any
    allocation to married-separate filers, group members or objects. -/
def ceiling (state : Bool) (allCost : Nat) :=
  if state then 25000-(allCost-200000) else 2500000-(allCost-4000000)

theorem california_exhausted (cost : Nat) :
    ceiling true cost = 0 ↔ cost ≥ 225000 := by simp [ceiling]; omega
theorem federal_exhausted (cost : Nat) :
    ceiling false cost = 0 ↔ cost ≥ 6500000 := by simp [ceiling]; omega

inductive Object where
  | tangible1245 | offShelfSoftware | expansionRealProperty
  | suv | lodgingExpansion | ineligible
  deriving Repr, DecidableEq, ToJson, FromJson

/-- The enumerated classes are disjoint. SUV is beyond the §280F
    passenger limit. A separate per-item limit is applied here. -/
def eligibleCost (state : Bool) (kind : Object) (businessBasis : Nat) :=
  match kind with
  | .ineligible => 0
  | .tangible1245 => businessBasis
  | .suv => min businessBasis (if state then 25000 else 31300)
  | _ => if state then 0 else businessBasis

structure Year where
  qualifyingPurchases : Nat
  newElection : Nat
  unexpiredCarry : Nat
  activeIncomeExcluding179 : Int
  deriving Repr, ToJson, FromJson

structure Split where
  current : Nat
  prior : Nat
  carryFromCurrent : Nat
  carryFromPrior : Nat
  deriving DecidableEq, Repr, ToJson

def split (state : Bool) (x : Year) : Split :=
  let available := min (ceiling state x.qualifyingPurchases) x.activeIncomeExcluding179.toNat
  let current := min x.newElection available
  let prior := min x.unexpiredCarry (available-current)
  ⟨current,prior,x.newElection-current,x.unexpiredCarry-prior⟩

theorem priority (s : Bool) (x : Year) :
    let p := split s x
    p.current+p.carryFromCurrent = x.newElection ∧
    p.prior+p.carryFromPrior = x.unexpiredCarry ∧
    p.prior+p.current ≤ ceiling s x.qualifyingPurchases ∧
    p.prior+p.current ≤ x.activeIncomeExcluding179.toNat ∧
    (p.carryFromCurrent > 0 → p.prior = 0) := by
  simp only [split]; omega

/-- Only a valid election can create a carry. -/
abbrev valid (state : Bool) (x : Year) :=
  x.newElection ≤ min (ceiling state x.qualifyingPurchases) x.qualifyingPurchases

def rule (s : Bool) := direct (fun x => decide (valid s x)) (split s)
def federal : Article "US:179" := ⟨rule false⟩
def individual : Article "CA:17255" := ⟨rule true⟩
def expansion : Article "CA:24356.1" := ⟨direct
  (fun x : Object × Nat => x.1 == .expansionRealProperty || x.1 == .lodgingExpansion)
  (fun x => eligibleCost true x.1 x.2)⟩

structure First where
  tangiblePersonalDepreciablePurchasedForTrade : Bool
  acquired : Nat
  life : Nat
  selectedBasisExcludingSubstitutedCost : Nat
  othersInGroupSelected : Nat

def additional (x : First) :=
  if x.tangiblePersonalDepreciablePurchasedForTrade && x.acquired ≥ 19590101 && x.life ≥ 6
  then (min x.selectedBasisExcludingSubstitutedCost (10000-x.othersInGroupSelected)+2)/5 else 0

theorem first_ceiling (x : First) :
    additional x ≤ 2000 ∧ additional x ≤ x.selectedBasisExcludingSubstitutedCost ∧
    (x.life < 6 → additional x = 0) := by
  unfold additional; split <;> simp_all <;> omega

inductive ElectionCA where
  | additional (x : First)
  | regular (x : Year)

def company : Article "CA:24356" :=
  ⟨direct (fun x : ElectionCA => match x with
    | .additional _ => true | .regular y => decide (valid true y))
    (fun x => match x with
      | .regular y => split true y
      | .additional y => ⟨additional y,0,0,0⟩)⟩

/-- Ordinary non-transfer disposition before all elected expense has
    been used. Return unused cost to basis, cancel that portion of the carry. -/
def sold (basis openForItem : Nat) : Nat × Nat := (basis+openForItem,0)

end TaxLaw.Machine

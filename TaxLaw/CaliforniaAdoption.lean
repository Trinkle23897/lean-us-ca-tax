import TaxLaw.AdoptionAssistance
namespace TaxLaw.Norms
open Lean
open PersonalCredit
def category17052 : AdoptionCost → Nat
  | .requiredLicensedOrDSS => 2 | .directTravel => 3 | .directUninsuredMedical => 4 | .other => 0
theorem agency_costs (c : AdoptionCost) :
    Lists.read (.logic .includeAny) [2,3,4]
       (OrdinaryBase.matchedFacts [2,3,4] (· == category17052 c)) =
          if c == .other then .review else .resolved (.test .included) := by
  cases c <;> decide +kernel
theorem california_child_limit (x : Adoption) :
    Quoted.interpret (.directive localMax) (some true) (conveyed none none) = yesEntry .deny true ∧
    adoptionCA x ≤ 2500 ∧
    (stateCost x ≥ 5000 → adoptionCA x = 2500) ∧
    (x.finalYear ≠ some 2025 → adoptionCA x = 0) := by
  refine ⟨legal_finding localMax (by check_words) rfl rfl _ rfl, ?_⟩
  have gate : x.finalYear ≠ some 2025 → stateCost x = 0 := by
    intro h; simp [stateCost,h]
  refine ⟨?_,?_,?_⟩
  · simp only [adoptionCA,California.adoption,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  · intro h; simp only [adoptionCA,California.adoption,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
                         California.percent,California.nearest];omega
  · intro t; rw [adoptionCA,gate t]; decide +kernel

-- Only the deduction for the same cost that generated the
-- allowed credit is reduced. State carry has no five-year limit.
def stateDeduction23 (sameCosts separateCosts allowedCredit : Nat) :=
  separateCosts+(sameCosts-allowedCredit)
def outstanding (claim : Nat) (netTaxes : List Nat) := netTaxes.foldl Nat.sub claim
theorem claiming_across_years (claim x y : Nat) (netTaxes : List Nat) :
    stateDeduction23 x y claim + min x claim = x+y ∧
    outstanding claim netTaxes = claim-netTaxes.sum := by
  refine ⟨by unfold stateDeduction23;omega,?_⟩
  induction netTaxes generalizing claim with
  | nil => simp [outstanding]
  | cons a xs ih => change outstanding (claim-a) xs = _;rw [ih];simp;omega

-- Confirm independently whether the state adoption benefit
-- exclusion incorporates the tribal amendment to §23(d). This
-- issue does not alter the public custody test for the CA credit.
def localBenefits (b : Benefits) (incorporatesTribal : Option Bool) : Option Nat :=
  let u := exclusion137 b
  let v := exclusion137 {b with child := {b.child with government :=
             if b.child.government == .indianTribe then .noFinding else b.child.government}}
  if u == v then some u else incorporatesTribal.map (fun t => if t then u else v)
theorem no_assumed_conformity (b : Benefits) :
    (b.child.government ≠ .indianTribe → localBenefits b none = some (exclusion137 b)) ∧
    (localBenefits b (some true) ≠ localBenefits b (some false) → localBenefits b none = none) := by
  constructor
  · intro h; simp [localBenefits,h]
  · simp only [localBenefits];split <;> simp
end TaxLaw.Norms

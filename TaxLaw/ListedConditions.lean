import TaxLaw.PrintedEffect
namespace TaxLaw.Lists
open Lean
-- In a statutory conjunction the neutral truth value is true.
-- One known failure is conclusive. For alternatives the polarity is
-- reversed. Missing evidence is never assigned a default truth value.
abbrev Checks := List (Option Bool)

def combine (allRequired : Bool) (xs : Checks) : Option Bool :=
  if some (!allRequired) ∈ xs then some (!allRequired)
  else if none ∈ xs then none
  else some allRequired

inductive Completes : Checks → List Bool → Prop
  | empty : Completes [] []
  | supplied (h : Completes as bs) : Completes (some b :: as) (b :: bs)
  | openItem (h : Completes as bs) : Completes (none :: as) (b :: bs)

theorem fill (xs : Checks) (b : Bool) :
    Completes xs (xs.map (fun x => x.getD b)) := by
  induction xs with
  | nil => exact .empty
  | cons a as ih => cases a
                    · exact .openItem ih
                    · exact .supplied ih

theorem supported (h : Completes xs ys) (b : Bool) :
    (some b ∈ xs → b ∈ ys) ∧ (b ∈ ys → some b ∈ xs ∨ none ∈ xs) := by
  induction h <;> simp_all <;> grind

def resolved (allRequired : Bool) (ys : List Bool) : Bool :=
  if (!allRequired) ∈ ys then !allRequired else allRequired

theorem conjunction (ys : List Bool) :
    resolved true ys = true ↔ ∀ b ∈ ys, b = true := by
  simp [resolved]

theorem alternatives (ys : List Bool) :
    resolved false ys = true ↔ true ∈ ys := by simp [resolved]

theorem decisive (q : Bool) (decided : combine q xs = some b) (caseFacts : Completes xs ys) :
    resolved q ys = b := by
  obtain ⟨fwd,back⟩ := supported caseFacts (!q)
  unfold combine at decided
  unfold resolved
  grind

theorem disagreement (q : Bool) (xs : Checks) (openCase : combine q xs = none) :
    ∃ a b, Completes xs a ∧ Completes xs b ∧ resolved q a ≠ resolved q b := by
  have unknown : none ∈ xs ∧ some (!q) ∉ xs := by unfold combine at openCase; grind
  let first := xs.map (fun x => x.getD q)
  let other := xs.map (fun x => x.getD (!q))
  have yes : (!q) ∈ other := List.mem_map.mpr ⟨none,unknown.1,rfl⟩
  have no : (!q) ∉ first := by
    intro h
    obtain ⟨v,mem,eq⟩ := List.mem_map.mp h
    cases v with
    | none => simp at eq
    | some v =>
      have : v = !q := eq
      exact unknown.2 (this ▸ mem)
  exact ⟨first, other, fill .., fill .., by simp [resolved,yes,no]⟩

theorem every_completion (q : Bool) (xs : Checks) (b : Bool) :
    combine q xs = some b ↔ ∀ ys, Completes xs ys → resolved q ys = b := by
  constructor
  · exact fun h _ k => decisive q h k
  · intro h
    cases got : combine q xs with
    | none =>
      obtain ⟨x,y,i,j,neq⟩ := disagreement q xs got
      exact (neq ((h _ i).trans (h _ j).symm)).elim
    | some b' =>
      have k := fill xs true
      rw [← decisive q got k,h _ k]

-- "Includes all of the following" names alternatives. A match
-- establishes inclusion. Failure to match cannot establish exclusion.
inductive Relation where
  | allOf | anyOf | includeAny | excludeAny | barsAny
  deriving ToJson, FromJson, DecidableEq, Repr

inductive Finding where
  | condition (met : Bool) | included | excluded | exceptionApplies
  deriving ToJson, Repr, DecidableEq

def supports : Relation → Bool → Option Finding
  | .allOf, b | .anyOf, b => some (.condition b)
  | .includeAny, true => some .included
  | .excludeAny, true => some .excluded
  | .barsAny, true => some .exceptionApplies
  | _, _ => none

def conclusion (r : Relation) (xs : Checks) :=
  (combine (r == .allOf) xs).bind (supports r)

theorem only_entailed (r : Relation) (xs : Checks) (out : Finding) :
    conclusion r xs = some out ↔ ∃ b,
      (∀ ys, Completes xs ys → resolved (r == .allOf) ys = b) ∧ supports r b = some out := by
  simp only [conclusion,Option.bind_eq_some_iff, every_completion]

theorem one_way (xs : Checks) :
    (conclusion .includeAny xs = some .included ↔ some true ∈ xs) ∧
    (conclusion .excludeAny xs = some .excluded ↔ some true ∈ xs) ∧
    (conclusion .barsAny xs = some .exceptionApplies ↔ some true ∈ xs) := by
  simp only [conclusion, show (Relation.includeAny == .allOf) = false from rfl,
    show (Relation.excludeAny == .allOf) = false from rfl, show (Relation.barsAny == .allOf) = false from rfl]
  by_cases hit : some true ∈ xs <;> by_cases missing : none ∈ xs <;>
    simp [combine,hit,missing,supports]
end TaxLaw.Lists

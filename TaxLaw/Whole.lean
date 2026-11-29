import TaxLaw.Rules
import TaxLaw.Evidence

namespace TaxLaw.Whole
open Evidence
/-! Section-level obligations. Outcomes can describe duties, permission,
    deadlines or a set of consequences, as well as amounts. An exception
    resolver can itself contain arbitrarily many ordered branches.
    The separate predicate 'accepted' concerns the correctness of the
    legal reading, including annual operation, dependencies and omissions.
    No axiom asserts that a reading is accepted. -/
structure Specification where
  Case : Type
  Effect : Type
  applies : Case → Prop
  exception : Case → Prop
  outside : Case → Effect
  ordinary : Case → Effect
  special : Case → Effect

abbrev Approval := Anchor → Nat → Specification → Prop

/-- A verified interpretation whose legal adequacy and scope still need review. -/
structure Draft where
  sectionVersion : Anchor
  year : Nat
  spec : Specification
  evaluate : spec.Case → spec.Effect
  correct : ∀ x, Rules.Clauses (spec.applies x) (spec.exception x)
    (spec.outside x) (spec.ordinary x) (spec.special x) (evaluate x)

structure Certificate (accepted : Approval) extends Draft where
  basis : accepted sectionVersion year spec

variable {accepted : Approval}

def attest (d : Draft) (basis : accepted d.sectionVersion d.year d.spec) : Certificate accepted :=
  ⟨d,basis⟩

theorem proposed_only (d : Draft) :
    (∃ q : Certificate accepted, q.toDraft = d) ↔ accepted d.sectionVersion d.year d.spec := by
  constructor
  · rintro ⟨c,rfl⟩; exact c.basis
  · intro h; exact ⟨attest d h,rfl⟩

def hasModel (ds : List Draft) (k : Anchor) (y : Nat) :=
  ds.any (fun d => decide (d.sectionVersion = k ∧ d.year = y))

def allModelled (required : List Anchor) (ds : List Draft) (y : Nat) :=
  !required.isEmpty && required.all (fun k => hasModel ds k y)

def approved (xs : List (Certificate accepted)) (k : Anchor) (y : Nat) :=
  xs.any (fun r => decide (r.sectionVersion = k ∧ r.year = y))

def complete (required : List Anchor) (xs : List (Certificate accepted)) (y : Nat) :=
  !required.isEmpty && required.all (fun k => approved xs k y)

theorem approved_only (xs : List (Certificate accepted)) (k : Anchor) (y : Nat)
    (yes : approved xs k y = true) : ∃ s, accepted k y s := by
  simp only [approved,List.any_eq_true,decide_eq_true_eq] at yes
  obtain ⟨c,_,hk,hy⟩ := yes
  exact ⟨c.spec,hk ▸ hy ▸ c.basis⟩

theorem complete_iff (required : List Anchor) (xs : List (Certificate accepted)) (y : Nat) :
    complete required xs y = true ↔ required ≠ [] ∧
    ∀ k ∈ required, ∃ r ∈ xs, r.sectionVersion = k ∧ r.year = y := by
  simp [complete,approved]

theorem models_required (required : List Anchor) (ds : List Draft) (xs : List (Certificate accepted))
    (fromRegistry : ∀ r ∈ xs, r.toDraft ∈ ds) (y : Nat) (valid : complete required xs y) :
    allModelled required ds y := by
  obtain ⟨ne,all⟩ := (complete_iff _ _ _).mp valid
  simp only [allModelled, hasModel, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine ⟨by simpa using ne, ?_⟩
  intro k member
  obtain ⟨r,hr,s,z⟩ := all k member
  exact ⟨r.toDraft,fromRegistry r hr,s,z⟩

theorem cannot_fill_gap (required : List Anchor) (xs : List (Certificate accepted)) (y : Nat)
    (k : Anchor) (needed : k ∈ required) (unreviewed : ∀ s, ¬accepted k y s) :
    complete required xs y = false := by
  cases h : complete required xs y with
  | false => rfl
  | true =>
    obtain ⟨r,_,hk,hy⟩ := ((complete_iff _ _ _).mp h).2 k needed
    exact False.elim (unreviewed r.spec (hk ▸ hy ▸ r.basis))

/-- Present status, independent of any external review standard.
    Partial calculations, syntax matches and example answers do not
    inhabit the type of a complete section certificate. -/
def signed (standard : Approval) : List (Certificate standard) := []

theorem pending (required : List Anchor) (standard : Approval) (y : Nat) :
    complete required (signed standard) y = false := by
  cases required <;> simp [complete,approved,signed]

end TaxLaw.Whole

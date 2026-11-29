import Lean.Data.Json

/-! Evidence applies ONLY to the given fragment. The digest is over the
    normalized text unit in one pinned official edition. External code
    reconstructs and checks the unit and digest. Legal interpretation and
    annual applicability must be established independently. -/
namespace TaxLaw.Evidence

structure Anchor where
  key : String
  digest : String
  deriving Repr, DecidableEq, Lean.ToJson

structure Witness where
  label : String
  statement : Prop
  proof : statement

def witness (name : String) {p : Prop} (term : p) : Witness := ⟨name,p,term⟩

structure Fragment where
  topic : String
  year : Nat
  anchors : List Anchor
  facts : List Witness

def covers (f : Fragment) (x : Anchor) (yr : Nat) : Prop :=
  yr = f.year ∧ x ∈ f.anchors ∧ f.facts ≠ []

/-- Existence of local witnesses never supplies a whole-section
    specification. A complete review would also have to account for
    unregistered text, exceptions, cross references and time rules. -/
def evidenced (items : List Fragment) (x : Anchor) (yr : Nat) :=
  items.any fun f => yr == f.year && decide (x ∈ f.anchors) && !f.facts.isEmpty

theorem evidence_iff (items : List Fragment) (x : Anchor) (yr : Nat) :
    evidenced items x yr = true ↔ ∃ f ∈ items, covers f x yr := by
  simp [evidenced,covers,and_assoc]

theorem source_change (key before after : String) (ne : before ≠ after) (y : Nat)
    (items : List Fragment)
    (bound : ∀ f ∈ items, ∀ a ∈ f.anchors, a.key = key → a.digest = before) :
    evidenced items ⟨key,after⟩ y = false := by
  by_cases h : evidenced items ⟨key,after⟩ y = true
  · obtain ⟨f,hf,_,ha,_⟩ := (evidence_iff _ _ _).mp h
    exact False.elim (ne (bound f hf ⟨key,after⟩ ha rfl).symm)
  · simp_all

theorem unknown_year (items : List Fragment) (x : Anchor) (yr : Nat)
    (h : ∀ f ∈ items, f.year ≠ yr) : evidenced items x yr = false := by
  by_cases k : evidenced items x yr = true
  · obtain ⟨f,hf,hy,_⟩ := (evidence_iff _ _ _).mp k
    exact False.elim (h f hf hy.symm)
  · simp_all

end TaxLaw.Evidence

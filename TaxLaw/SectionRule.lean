import TaxLaw.Paragraphs
import TaxLaw.IndexProof
namespace TaxLaw.SectionRule
open Lean
open Whole

-- A cursor is just an address. The equality checked at the call
-- site proves which typed draft, law version and year it denotes.
def cursor : Registry → Nat → Draft
  | .one d, _ => d
  | .fork n l r,i => if i < n then cursor l i else cursor r (i-n)

theorem positioned (t : Registry) (n : Nat) : cursor t n ∈ t.rows := by
  induction t generalizing n with
  | one d => simp [Registry.rows,cursor]
  | fork j l r left right =>
    simp only [Registry.rows,cursor,List.mem_append]
    split
    · exact .inl (left n)
    · exact .inr (right (n-j))

inductive Branch where
  | outside | ordinary | special
  deriving DecidableEq, Repr

def premise (d : Draft) (x : d.spec.Case) : Branch → Prop
  | .outside => ¬d.spec.applies x
  | .ordinary => d.spec.applies x ∧ ¬d.spec.exception x
  | .special => d.spec.applies x ∧ d.spec.exception x

def consequence (d : Draft) (x : d.spec.Case) : Branch → d.spec.Effect
  | .outside => d.spec.outside x
  | .ordinary => d.spec.ordinary x
  | .special => d.spec.special x

theorem outcome (d : Draft) (x : d.spec.Case) (b : Branch) (h : premise d x b) :
    d.evaluate x = consequence d x b := by
  obtain ⟨o,r,e⟩ := d.correct x
  cases b with
  | outside => exact o h
  | ordinary => exact r h.1 h.2
  | special => exact e h.1 h.2

def verified (d : Draft) :=
  ∀ (x : d.spec.Case) (y : d.spec.Effect), d.evaluate x = y ↔
    ∃ b, premise d x b ∧ consequence d x b = y ∧ ∀ t, premise d x t → t = b

theorem one_reason (d : Draft) : verified d := by
  intro x y
  have distinct (b t : Branch) (u : premise d x b) (v : premise d x t) : t = b := by
    cases t <;> cases b <;> simp_all [premise]
  constructor
  · rintro rfl
    suffices h : ∃ b, premise d x b by
      obtain ⟨b,h⟩ := h
      exact ⟨b,h,(outcome d x b h).symm,fun t p => distinct b t h p⟩
    by_cases h : d.spec.applies x
    · by_cases exc : d.spec.exception x
      · exact ⟨.special,h,exc⟩
      · exact ⟨.ordinary,h,exc⟩
    · exact ⟨.outside,h⟩
  · rintro ⟨b,p,eq,_⟩
    exact (outcome d x b p).trans eq

def forVersion (t : Registry) (d : Draft) (k : Evidence.Anchor) (y : Nat) : Prop :=
  d ∈ t.rows ∧ d.sectionVersion = k ∧ d.year = y ∧ verified d

theorem individual (t : Registry) (i : Nat) (d : Draft) (k : Evidence.Anchor) (y : Nat)
    (exactModel : cursor t i = d) (identity : d.sectionVersion = k) (period : d.year = y) :
    forVersion t d k y :=
  ⟨exactModel ▸ positioned t i,identity,period,one_reason d⟩

-- This does not assert the outside effect is zero. In an attached
-- rule it may indicate that the applicable version is unresolved.
theorem check_branch (d : Draft) (x : d.spec.Case) (y : d.spec.Effect)
    (b : Branch) (h : premise d x b) :
    (d.evaluate x = y ↔ consequence d x b = y) := by rw [outcome d x b h]
end TaxLaw.SectionRule

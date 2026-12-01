import TaxLaw.ParagraphJudgments

namespace TaxLaw.ReviewEvidence
open Lean CodeConstructionLaw

/-- Effects of a question prompted by a statutory cross-reference or a
    pending determination. All currency amounts in cents are signed. -/
inductive Effect where
  | duty (what : String)
  | right (what : String)
  | barred (what : String)
  | finding (what : String) (met : Bool)
  | units (unit : String) (n : Int)
  | cents (amount : Int)
  | ratio (numerator : Int) (denominator : Nat)
  | date (value : California.Date)
  | reference (citation : String)
  | missing (fact : String)
  | conflict (reason : String)
  deriving Repr, ToJson, DecidableEq

/-- Each follow-up has its own input type and reuses the conditional
    decision procedure of the original ordered paragraph proofs. -/
structure Rule where
  Facts : Type
  terms : Facts → List (Norm Effect)
  sample : Facts
  encode : Facts → Json
  decode : Json → Except String Facts
  literal : Facts → String

def rule {α : Type} [Repr α] [ToJson α] [FromJson α]
    (terms : α → List (Norm Effect)) (sample : α) : Rule :=
  ⟨α, terms, sample, toJson, fromJson?, fun x => (repr x).pretty 1000000⟩

def Rule.answer (r : Rule) (x : r.Facts) : List (Judgment Effect) :=
  (r.terms x).map judge

theorem outcome_at (r : Rule) (x : r.Facts) (i : Nat) (target : Effect) :
    ((r.answer x)[i]? = some (.enacted target) ↔
      ∃ s, (r.terms x)[i]? = some s ∧ s.condition ∧ ¬ s.exception ∧ s.effect = target) ∧
    ((r.answer x)[i]? = some .excepted ↔
      ∃ s, (r.terms x)[i]? = some s ∧ s.condition ∧ s.exception) ∧
    ((r.answer x)[i]? = some .unmet ↔
      ∃ s, (r.terms x)[i]? = some s ∧ ¬ s.condition) := by
  have active (s : Norm Effect) := (three_judgments s target).1
  have excluded (s : Norm Effect) := (three_judgments s target).2.1
  have absent (s : Norm Effect) := (three_judgments s target).2.2
  simp only [Rule.answer, List.getElem?_map, Option.map_eq_some_iff, active,
    excluded, absent, iff_self, and_self]
end TaxLaw.ReviewEvidence

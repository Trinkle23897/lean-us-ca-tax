import TaxLaw.ReadingEveryParagraph
import TaxLaw.DealerAdvance

/-! Public queries for previously attached, single-paragraph Articles.
The decision comes from the Article. Factored predicates come with an
equality to that decision, so a change to the underlying condition,
exception or result has to be reconciled before the query will build. -/
namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw SourceReading

inductive Value where
  | natural (n : Nat)
  | integer (i : Int)
  | flag (affirmative : Bool)
  | text (words : String)
  | date (day : California.Date)
  | pair (first second : Value)
  | absent
  | present (v : Value)
  deriving Repr, DecidableEq, ToJson

class AsValue (α : Type) where
  encode : α → Value

open AsValue
instance : AsValue Nat := ⟨.natural⟩
instance : AsValue Int := ⟨.integer⟩
instance : AsValue Bool := ⟨.flag⟩
instance : AsValue String := ⟨.text⟩
instance : AsValue California.Date := ⟨.date⟩
instance [AsValue α] [AsValue β] : AsValue (α × β) :=
  ⟨fun x => .pair (encode x.1) (encode x.2)⟩
instance [AsValue α] : AsValue (Option α) :=
  ⟨fun x => match x with | none => .absent | some y => .present (encode y)⟩

inductive Finding where
  | holds
  | conditionalTest (met : Bool)
  | result (answer : Value)
  deriving DecidableEq, Repr, ToJson

/-- A single predicate which is not decomposed further. -/
def predicate (d : Decision Bool) : Norm Finding :=
  clause (d = .effect true) False .holds

theorem predicate_iff (d : Decision Bool) :
    judge (predicate d) = .enacted .holds ↔ d = .effect true := by
  simp [predicate, judge, clause]

def qualified (d : Decision Bool) (trigger exclusion : Bool)
    (_same : d = .effect (trigger && !exclusion)) : Norm Finding :=
  clause trigger exclusion .holds

theorem qualified_iff (d : Decision Bool) (a e : Bool)
    (h : d = .effect (a && !e)) :
    (judge (qualified d a e h) = .enacted .holds ↔ d = .effect true) ∧
    (judge (qualified d a e h) = .excepted ↔ a = true ∧ e = true) := by
  subst d
  cases a <;> cases e <;> simp [judge, qualified, clause]

/-- Expose the antecedent of an implication. If it holds, show whether
the required condition is met. An unmet antecedent is a distinct result. -/
def implication (d : Decision Bool) (trigger requirement : Bool)
    (_same : d = .effect (!trigger || requirement)) : Norm Finding :=
  clause trigger False (.conditionalTest requirement)

theorem implication_iff (d : Decision Bool) (a b : Bool)
    (h : d = .effect (!a || b)) :
    (judge (implication d a b h) = .enacted (.conditionalTest false) ↔
      d = .effect false) ∧
    (judge (implication d a b h) = .unmet ↔ a = false) := by
  subst d
  cases a <;> cases b <;> simp [judge, implication, clause]

def computed [AsValue α] : Decision α → Norm Finding
  | .effect y => clause True False (.result (encode y))
  | .outside | .review => clause False False .holds

theorem computed_iff [AsValue α] (d : Decision α) (v : Value) :
    judge (computed d) = .enacted (.result v) ↔
      ∃ y, d = .effect y ∧ encode y = v := by
  cases d <;> simp [judge, computed, clause]

def optional [AsValue α] : Decision (Option α) → Norm Finding
  | .effect (some y) => clause True False (.result (encode y))
  | .effect none | .review | .outside => clause False False .holds

theorem optional_iff [AsValue α] (d : Decision (Option α)) (v : Value) :
    judge (optional d) = .enacted (.result v) ↔
      ∃ y, d = .effect (some y) ∧ encode y = v := by
  cases d with
  | effect x => cases x <;> simp [judge, optional, clause]
  | outside | review => simp [judge, optional, clause]

/-- Preserve both branches, including a prescribed zero amount. -/
def alternative [AsValue α] (d : Decision α) (test : Prop) [Decidable test]
    (yes no : α) (_same : d = .effect (if test then yes else no)) : List (Norm Finding) :=
  [clause test False (.result (encode yes)),
   clause (¬ test) False (.result (encode no))]

theorem alternative_iff [AsValue α] (d : Decision α) (test : Prop) [Decidable test]
    (yes no : α) (h : d = .effect (if test then yes else no)) (v : Value) :
    Judgment.enacted (.result v) ∈ (alternative d test yes no h).map judge ↔
      ∃ y, d = .effect y ∧ encode y = v := by
  subst d
  by_cases p : test <;> simp [p, judge, alternative, clause, eq_comm]
end TaxLaw.SingleDecisionsLaw

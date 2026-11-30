import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
variable {α β : Type}

/-- One independent legal conclusion. Several conclusions can flow from the same
    sentence. The two propositions are the inputs to the decision procedure. -/
structure Norm (α : Type) where
  condition : Prop
  exception : Prop
  test : Decidable condition
  testException : Decidable exception
  effect : α

def clause (condition exception : Prop) [d : Decidable condition] [e : Decidable exception]
    (effect : α) : Norm α := ⟨condition,exception,d,e,effect⟩

inductive Judgment (α : Type) where
  | unmet | excepted | enacted (effect : α)
  deriving Repr, ToJson, DecidableEq

def judge (n : Norm α) : Judgment α :=
  letI := n.test
  letI := n.testException
  if n.condition then if n.exception then .excepted else .enacted n.effect
  else .unmet

theorem three_judgments (s : Norm α) (v : α) :
    (judge s = .enacted v ↔ s.condition ∧ ¬s.exception ∧ s.effect=v) ∧
    (judge s = .excepted ↔ s.condition ∧ s.exception) ∧
    (judge s = .unmet ↔ ¬s.condition) := by
  by_cases h : s.condition <;> by_cases e : s.exception <;> simp [judge,h,e]

/-- Outer indices correspond to the ordered, normalized source body.
    Inner indices enumerate conclusions, including separate exception effects. -/
structure Plan (α : Type) where
  source : String
  rows : List (List (Norm α))

def sentence (k : String) (rule : Norm α) : Plan α := ⟨k,[[rule]]⟩
abbrev Judgments (α : Type) := List (List (Judgment α))
def decidePlan (p : Plan α) : Judgments α := p.rows.map (List.map judge)
def coveredRows (p : Plan α) (words : List String) : Prop :=
   p.rows.length=words.length ∧ p.rows.all (!·.isEmpty)

def readPlan (plan : β → Plan α) (k : String) (x : β) : Option (Resolution (Judgments α)) :=
  let p := plan x
  if p.source=k then some (.onlyWhen true [] (decidePlan p)) else none

theorem right_section_only (f : β → Plan α) (k : String) (x : β) (a : Judgments α) :
    resolve (readPlan f k) x=some a ↔ (f x).source=k ∧ decidePlan (f x)=a := by
  by_cases h : (f x).source=k <;>
    simp [resolve,readPlan,h,Resolution.result,Resolution.onlyWhen]

def claimAt (rows : List (List α)) (i j : Nat) := rows[i]?.bind (·[j]?)

theorem decision_at (p : Plan α) (i j : Nat) :
   claimAt (decidePlan p) i j = (claimAt p.rows i j).map judge := by
  simp only [claimAt,decidePlan,List.getElem?_map]
  cases p.rows[i]? <;> simp

theorem every_effect_iff (p : Plan α) (i j : Nat) (v : α) :
    claimAt (decidePlan p) i j=some (.enacted v) ↔
    ∃ n, claimAt p.rows i j=some n ∧ n.condition ∧ ¬n.exception ∧ n.effect=v := by
  rw [decision_at,Option.map_eq_some_iff]
  have known (n : Norm α) := (three_judgments n v).1
  simp only [known]

theorem every_paragraph_answered (p : Plan α) (words : List String)
    (covered : coveredRows p words) (i : Nat) :
     (∃ x, claimAt (decidePlan p) i 0=some x) ↔ i<words.length := by
  rw [decision_at]
  constructor
  · rintro ⟨x,h⟩
    by_cases bounds : i < words.length
    · exact bounds
    · have missing : p.rows[i]?=none := List.getElem?_eq_none (by rw [covered.1]; omega)
      simp [claimAt,missing] at h
  · intro here
    have h : i<p.rows.length := by rw [covered.1]; exact here
    have present := List.all_eq_true.mp covered.2 _ (List.getElem_mem h)
    simp only [claimAt,List.getElem?_eq_getElem h,Option.bind_some]
    cases z : p.rows[i] with
    | nil => simp [z] at present
    | cons a tail => exact ⟨judge a,rfl⟩
end TaxLaw.CodeConstructionLaw

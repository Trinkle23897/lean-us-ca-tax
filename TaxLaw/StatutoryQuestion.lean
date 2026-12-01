import TaxLaw.Evidence

namespace TaxLaw.StatutoryQuestion
open Lean

/-- A proposed, falsifiable change to one leaf in a public example. -/
structure Probe where
  claim : Nat
  path : List String
  before : Json
  change : Json
  expected : String
  deriving FromJson, ToJson

structure Issue where
  first : Nat
  past : Nat
  position : Nat
  offset : Nat
  excerpt : String
  reading : String
  finding : String
  probe : Option Probe
  deriving FromJson, ToJson

def Issue.bound (rows : Array (String × String)) (q : Issue) : Bool :=
  match rows[q.position]? with
  | none => false
  | some (_, s) =>
    !q.reading.isEmpty && !q.finding.isEmpty && q.first ≤ q.position && q.position < q.past &&
      (s.isEmpty || !q.excerpt.isEmpty) && q.offset + q.excerpt.length ≤ s.length &&
      ((s.drop q.offset).take q.excerpt.length).toString == q.excerpt

/-- Ordered, disjoint, nonempty intervals. Each interval has one focal
    passage. Adjacent cells of a statutory table can share a question. -/
def partition (first past : Nat) : List Issue → Bool
  | [] => first == past
  | x::xs => x.first == first && first < x.past && x.past ≤ past && partition x.past past xs

def Issue.touches (i : Nat) (q : Issue) := q.first ≤ i && i < q.past

theorem count_groups (groups : List Issue) (first past i : Nat)
    (good : partition first past groups) :
    (groups.filter (Issue.touches i)).length = if first ≤ i ∧ i < past then 1 else 0 := by
  induction groups generalizing first with
  | nil =>
    simp [partition] at good
    simp [good]
  | cons q groups step =>
    simp only [partition, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at good
    have n := step q.past good.2
    simp only [List.filter_cons, Issue.touches, Bool.and_eq_true, decide_eq_true_eq]
    grind

theorem quoted (body : Array (String × String)) (groups : List Issue)
    (good : groups.all (Issue.bound body)) (q : Issue) (mem : q ∈ groups) :
    q.first ≤ q.position ∧ q.position < q.past ∧
    ∃ id line, body[q.position]? = some (id, line) ∧
      ((line.drop q.offset).take q.excerpt.length).toString = q.excerpt := by
  have h := List.all_eq_true.mp good q mem
  cases e : body[q.position]? with
  | none => simp [Issue.bound, e] at h
  | some item =>
    obtain ⟨name, text⟩ := item
    simp [Issue.bound, e] at h
    exact ⟨by grind, by grind, name,text,rfl,h.2⟩

inductive Observation where
  | noTest
  | rejected (reason : String)
  | compared (agreed : Bool) (original current : Json) (changedPositions : Array Nat)
  deriving ToJson

end TaxLaw.StatutoryQuestion

import TaxLaw.ReferenceDirection
namespace TaxLaw.Priority
open Lean
/-- Half-open range of ordered printed positions in a fixed edition.
    A digest identifies a normalized section record, not a tax year. -/
structure Address where
  key : String
  sha256 : String
  first : Nat
  past : Nat
  deriving Repr,DecidableEq,FromJson,ToJson

def Address.anchor (a : Address) : Evidence.Anchor := ⟨a.key,a.sha256⟩
def Address.within (a : Address) (v : Evidence.Anchor) (body : List (String × String)) :=
  a.anchor = v ∧ a.first < a.past ∧ a.past ≤ body.length

structure Sentence where
  op : Relation
  upper : Bool
  designation : String
  expected : Option Address
  deriving Repr,DecidableEq,FromJson,ToJson

def Sentence.render (s : Sentence) := s.op.word s.upper ++ s.designation
def Sentence.valid (s : Sentence) := !s.designation.isEmpty

structure Finding where
  examined : Option Address
  operativeTextAndScopeConfirmed : Bool
  question : Issue
  established : Option Bool
  deriving Repr,DecidableEq,FromJson,ToJson

def decideReference (s : Sentence) (f : Finding) : Option RuleEffect :=
  if f.operativeTextAndScopeConfirmed && f.question == s.op.issue &&
      s.expected.isSome && f.examined == s.expected then
    f.established.map (apply s.op.issue)
  else none

def Entails (s : Sentence) (f : Finding) (result : RuleEffect) :=
  ∃ a b, s.expected = some a ∧ f.examined = some a ∧ f.operativeTextAndScopeConfirmed ∧
    f.question = s.op.issue ∧ f.established = some b ∧ result = apply s.op.issue b

theorem exact_question (s : Sentence) (f : Finding) (r : RuleEffect) :
    decideReference s f = some r ↔ Entails s f r := by
  unfold decideReference Entails
  cases s.expected <;> simp [Option.map_eq_some_iff] <;> grind

theorem insufficient (s : Sentence) (f : Finding)
    (gap : s.expected = none ∨ f.examined ≠ s.expected ∨
      f.operativeTextAndScopeConfirmed = false ∨ f.question ≠ s.op.issue ∨ f.established = none) :
    decideReference s f = none := by
  cases h : decideReference s f
  · rfl
  · obtain ⟨_,_,_⟩ := (exact_question _ _ _).mp h
    grind

def answer (a : Address) (i : Issue) (finding : Bool) : Finding :=
  ⟨some a,true,i,some finding⟩
end TaxLaw.Priority

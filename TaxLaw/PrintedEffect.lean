import TaxLaw.PrescribedEffect
import TaxLaw.ConditionTerms
import TaxLaw.PrintedProduct
import TaxLaw.ReferenceFacts
namespace TaxLaw.Quoted
open Lean
open California (Date)
open California.Statute (plusDays)

inductive Piece where
  | definition (rule : Term)
  | period (rule : Window)
  | threshold (rule : Threshold)
  | percentage (rule : Percent)
  | nominal (capital : Bool) (days : Nat)
  | reference (rule : Priority.Sentence)
  | implication (rule : Conditional.Rule)
  | directive (rule : Norms.Rule)
  deriving FromJson, ToJson, DecidableEq, Repr

def Piece.render : Piece → String
  | .definition r => r.render
  | .period r => r.render
  | .threshold r => r.render
  | .percentage p => p.render
  | .reference r => r.render
  | .implication r => r.render
  | .directive r => r.render
  | .nominal upper days => (California.Statute.Reading.deadline upper days).render

def Piece.valid : Piece → Bool
  | .definition r => !r.name.isEmpty && !r.criterion.isEmpty
  | .period r => r.tests.all (fun test => test.2.cut.valid)
  | .threshold r => (California.Statute.comparison? r.cue).isSome && r.dollars < 1000000000000
  | .percentage p => p.valid
  | .reference r => r.valid
  | .implication r => r.valid
  | .directive r => r.valid
  | .nominal _ n => n > 0 && n ≤ 366

inductive Facts where
  | definition (term : String) (meetsCriterion : Option Bool)
  | period (dates : Dates)
  | threshold (operativeDollars : Option Nat) (cents : Int)
  | percentage (facts : Basis)
  | nominal (trigger : Date)
  | reference (evidence : Priority.Finding)
  | implication (premise : Conditional.Premise)
  | directive (facts : Norms.Facts)
  deriving FromJson, ToJson, Repr

inductive Outcome where
  | member (result : Bool)
  | condition (result : Bool)
  | portion (rateResult : Product)
  | nominalDay (date : Date)
  | priority (relation : Priority.RuleEffect)
  | implication (answer : Conditional.Finding)
  | directive (answer : Norms.Result)
  deriving ToJson, Repr, DecidableEq

def decideLocal : Piece → Facts → Option Outcome
  | .definition r, .definition n b => (membership r n b).map Outcome.member
  | .period r, .period d => (r.test d).map Outcome.condition
  | .threshold r, .threshold v amount => (compareCents r v amount).map Outcome.condition
  | .percentage r, .percentage x => (testPortion r x).map Outcome.portion
  | .implication s, .implication e => (Conditional.decideLocal s e).map Outcome.implication
  | .directive s, .directive e => (Norms.decideLocal s e).map Outcome.directive
  | .reference s, .reference f => (Priority.decideReference s f).map Outcome.priority
  | .nominal _ n, .nominal t => if t.valid then some (.nominalDay (plusDays n t)) else none
  | _, _ => none

def AllPresent (p : Window) (q : Dates) :=
  ∀ e ∈ p.tests, testEdge q p.cycle e ≠ none

theorem cuts_resolve (p : Window) (q : Dates) (b : Bool) :
    p.test q = some b ↔ AllPresent p q ∧ (b = true ↔ ∀ e ∈ p.tests, holds q p.cycle e) := by
  have h : AllPresent p q ↔ p.test q ≠ none := by
    simp [AllPresent,missing_cut]
  rw [h,←every_cut]
  cases p.test q <;> cases b <;> simp

/-- The effects deliberately keep different questions separate. -/
inductive Supports : Piece → Facts → Outcome → Prop
  | member (h : Entails r n met b) : Supports (.definition r) (.definition n met) (.member b)
  | period (ok : AllPresent w d) (h : b = true ↔ ∀ t ∈ w.tests, holds d w.cycle t) :
      Supports (.period w) (.period d) (.condition b)
  | money (h : Satisfied t operative x b) :
      Supports (.threshold t) (.threshold operative x) (.condition b)
  | portion (h : Proportional p x r) : Supports (.percentage p) (.percentage x) (.portion r)
  | directive (h : Norms.Delivers r e v) : Supports (.directive r) (.directive e) (.directive v)
  | implication (h : Conditional.Supports r e v) : Supports (.implication r) (.implication e) (.implication v)
  | priority (h : Priority.Entails s f r) : Supports (.reference s) (.reference f) (.priority r)
  | days (v : t.valid = true) (d : day = plusDays n t) (ok : day.valid = true) :
      Supports (.nominal first n) (.nominal t) (.nominalDay day)

theorem local_iff (r : Piece) (x : Facts) (y : Outcome) :
    decideLocal r x = some y ↔ Supports r x y := by
  constructor
  · intro e
    cases r <;> cases x <;> simp only [decideLocal,Option.map_eq_some_iff] at e <;> try contradiction
    · obtain ⟨_,h,rfl⟩ := e
      exact .member ((entailment ..).mp h)
    · obtain ⟨_,h,rfl⟩ := e
      exact .period ((cuts_resolve ..).mp h).1 ((cuts_resolve ..).mp h).2
    · obtain ⟨_,h,rfl⟩ := e
      exact .money ((cent_test ..).mp h)
    · obtain ⟨_,h,rfl⟩ := e
      exact .portion ((product_check ..).mp h)
    · simp at e
      obtain ⟨valid,rfl⟩ := e
      exact .days valid rfl (California.Statute.plusDays_valid _ _ valid)
    · obtain ⟨_,h,rfl⟩ := e
      exact .priority ((Priority.exact_question ..).mp h)
    · obtain ⟨_,h,rfl⟩ := e
      exact .implication ((Conditional.conclusion ..).mp h)
    · obtain ⟨_,h,rfl⟩ := e
      exact .directive ((Norms.exact_situations ..).mp h)
  · intro h
    cases h with
    | member v => simp [decideLocal,(entailment ..).mpr v]
    | money v => simp [decideLocal,(cent_test ..).mpr v]
    | period ok v => simp [decideLocal,(cuts_resolve ..).mpr ⟨ok,v⟩]
    | portion h => simp [decideLocal,(product_check ..).mpr h]
    | implication h => simp [decideLocal,(Conditional.conclusion ..).mpr h]
    | directive h => simp [decideLocal,(Norms.exact_situations ..).mpr h]
    | priority h => simp [decideLocal,(Priority.exact_question ..).mpr h]
    | days v eq _ => simp [decideLocal,v,eq]

inductive Result where
  | outside | review | resolved (localEffect : Outcome)
  deriving ToJson, Repr, DecidableEq

def interpret (p : Piece) (applicable : Option Bool) (x : Facts) : Result :=
  if !p.valid then .review else
  match applicable with
  | none => .review
  | some false => .outside
  | some true => ((decideLocal p x).map Result.resolved).getD .review

def Piece.illustration : Piece → List (Option Bool)
  | .period x => yearsIfCalendar x
  | _ => []

-- Equal expressions share a checked rendering but not their positions.
structure Surface where
  printed : String
  piece : Piece
  years : List (Option Bool)
  exact : printed = piece.render
  valid : piece.valid = true
  illustrationOk : piece.illustration = years

structure Mark extends Surface where
  locator : String
  before : String
  after : String
  fullText : String
  placed : fullText = before ++ printed ++ after

def Mark.line (m : Mark) := (m.locator,m.fullText)

theorem marked (m : Mark) (g : Option Bool) (x : Facts) (y : Outcome) :
    (interpret m.piece g x = .resolved y ↔ g = some true ∧ Supports m.piece x y) ∧
    (interpret m.piece g x = .outside ↔ g = some false) ∧
    (g = none → interpret m.piece g x = .review) := by
  simp only [interpret,m.valid,Bool.not_true,Bool.false_eq_true,↓reduceIte,←local_iff]
  cases g with
  | none => simp
  | some b => cases b <;> cases decideLocal m.piece x <;> simp

theorem bound_effect (m : Mark) (words : List (String × String)) (i : Nat)
    (position : words[i]? = some m.line) :
    words[i]? = some (m.locator,m.before ++ m.piece.render ++ m.after) ∧
      ∀ g x y, interpret m.piece g x = .resolved y ↔ g = some true ∧ Supports m.piece x y :=
  ⟨by simpa only [Mark.line,m.placed,m.exact] using position,
   fun g x y => (marked m g x y).1⟩
end TaxLaw.Quoted

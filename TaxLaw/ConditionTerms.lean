import TaxLaw.ConditionProof
namespace TaxLaw.Conditional
open Lean
inductive Form where
  | ifTrailing | ifLeading | onlyIf | exactlyIf | unlessTrailing | unlessLeading
  deriving Repr, FromJson, ToJson, DecidableEq

def Form.link : Form → Link
  | .onlyIf => .necessary
  | .exactlyIf => .equivalent
  | .ifTrailing | .ifLeading => .sufficient
  | .unlessLeading | .unlessTrailing => .unlessCondition

structure Rule where
  form : Form
  condition : String
  consequence : String
  deriving Repr, FromJson, ToJson, DecidableEq

def Rule.render (r : Rule) : String :=
  match r.form with
  | .ifTrailing => r.consequence ++ " if " ++ r.condition
  | .onlyIf => r.consequence ++ " only if " ++ r.condition
  | .exactlyIf => r.consequence ++ " if and only if " ++ r.condition
  | .unlessTrailing => r.consequence ++ " unless " ++ r.condition
  | .ifLeading => "If " ++ r.condition ++ ", " ++ r.consequence
  | .unlessLeading => "Unless " ++ r.condition ++ ", " ++ r.consequence

def Rule.valid (r : Rule) := !r.condition.isEmpty && !r.consequence.isEmpty

structure Premise where
  -- True only after reviewing both propositions, negations,
  -- boundaries, attachments, dependencies and other limitations.
  logicalReadingConfirmed : Bool
  ask : Question
  establishedOther : Option Bool
  deriving Repr, FromJson, ToJson

def decideLocal (r : Rule) (e : Premise) :=
  if e.logicalReadingConfirmed then
    e.establishedOther.map (infer r.form.link e.ask)
  else none

def Supports (r : Rule) (e : Premise) (y : Finding) :=
  e.logicalReadingConfirmed ∧ ∃ x, e.establishedOther = some x ∧ Entails r.form.link e.ask x y

theorem conclusion (r : Rule) (e : Premise) (y : Finding) :
    decideLocal r e = some y ↔ Supports r e y := by
  cases h : e.logicalReadingConfirmed <;> simp [decideLocal,Supports,h,countermodels]

-- Render the literal leading word and the separating comma. This
-- auxiliary tactic does no inference and leaves a kernel proof.
theorem lead_join (a b c : List Char) :
    String.ofList (a++b++[',',' ']++c) =
      String.ofList a ++ String.ofList b ++ ", " ++ String.ofList c := by
  simp only [String.ofList_append]


end TaxLaw.Conditional

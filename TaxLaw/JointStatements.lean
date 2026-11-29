import TaxLaw.JointOutcomes
namespace TaxLaw.JointCondition
open Lean
open Lists (Line Mark Cue Bound Checks)
inductive Form where
  | ifAfter | onlyIf | butOnlyIf | ifAndOnlyIf | unlessAfter | ifBefore
  deriving Repr, FromJson, ToJson, DecidableEq

def Form.link : Form → Conditional.Link
  | .ifBefore | .ifAfter => .sufficient
  | .onlyIf | .butOnlyIf => .necessary
  | .ifAndOnlyIf => .equivalent
  | .unlessAfter => .unlessCondition

def Form.qualifier : Form → String
  | .onlyIf => " only "
  | .butOnlyIf => ", but only "
  | .ifAndOnlyIf => " if and only "
  | _ => " "

-- The last word of the preceding proposition cannot absorb
-- "only" in "only if", or "and" in "if and only if".
def Terminal (statement : String) : Prop :=
  ∃ before last : String, statement = before ++ " " ++ last ∧
    last ≠ "" ∧ last ≠ "only" ∧ last ≠ "and" ∧ last ≠ "but" ∧ ' ' ∉ last.toList

def Form.matchWords (f : Form) (m : Mark) (i : Nat)
    (body : List Line) (effect : String) : Prop :=
  match f,m.cue with
  | .ifBefore,.federal .capitalIf _ =>
    m.before = "" ∧ body[i+m.block.length]? = some (m.line.1,effect)
  | .ifBefore,_ => False
  | .unlessAfter,.federal .trailingUnless _ => m.before = effect ++ " " ++ ""
  | .unlessAfter,.stateTest .. => m.before = effect ++ " unless " ++ ""
  | .unlessAfter,_ => False
  | _,.federal .conditional _ => m.before = effect ++ f.qualifier ++ ""
  | _,.stateTest .. => m.before = effect ++ (f.qualifier ++ "if ") ++ ""
  | _,_ => False

structure Proposition where
  form : Form
  effectText : String
  allRequired : Bool
  indices : List Nat
  deriving DecidableEq, Repr, FromJson, ToJson

def Statement (p : Proposition) (m : Mark) (i : Nat) (body : List Line) : Prop :=
  Bound m body i ∧ m.op = .logic (if p.allRequired then .allOf else .anyOf) ∧
  m.indices i = p.indices ∧ p.form.matchWords m i body p.effectText ∧ Terminal p.effectText

structure Facts where
  scopeMeaningAndOtherProvisionsChecked : Option Bool
  operands : List (Nat × Option Bool)
  independentlyKnownConsequence : Option Bool
  deriving ToJson, FromJson, Repr

inductive Answer where
  | review | outside | read (options : Sheet)
  deriving ToJson, Repr, DecidableEq

def compute (p : Proposition) (e : Facts) : Sheet :=
  conclusions p.allRequired p.form.link (e.operands.map Prod.snd) e.independentlyKnownConsequence

def evaluate (p : Proposition) (e : Facts) : Answer :=
  match e.scopeMeaningAndOtherProvisionsChecked with
  | none => .review
  | some false => .outside
  | some true => if p.indices.Pairwise (· < ·) && 2 ≤ p.indices.length &&
      e.operands.map Prod.fst == p.indices then .read (compute p e) else .review

theorem direction_valid (p : Proposition) (m : Mark) (i : Nat) (body : List Line)
    (h : Statement p m i body) (e : Facts) (s : Sheet) :
    (evaluate p e = .read s ↔ e.scopeMeaningAndOtherProvisionsChecked = some true ∧
      e.operands.map Prod.fst = m.indices i ∧ s = compute p e) ∧
    (evaluate p e = .read s →
      ∀ b, permits s.consequence b ↔ ∃ x,
        Model p.allRequired p.form.link (e.operands.map Prod.snd) e.independentlyKnownConsequence (x,b)) := by
  obtain ⟨whereAt,op,indices,_⟩ := h
  have span := (Lists.bound_effect m body i whereAt).2.2.2.1
  have many := m.admissible
  simp only [Bool.and_eq_true,op,Lists.Operator.arityOk,decide_eq_true_eq] at many
  have n : 2 ≤ (m.indices i).length := by simpa [Mark.indices,Lists.entries] using many.1
  have ok : evaluate p e = .read s ↔ e.scopeMeaningAndOtherProvisionsChecked = some true ∧
      e.operands.map Prod.fst = m.indices i ∧ s = compute p e := by
    unfold evaluate
    cases e.scopeMeaningAndOtherProvisionsChecked with
    | none => simp
    | some b => cases b <;> simp [←indices,span,n]; grind
  refine ⟨ok,?_⟩
  intro k
  rw [(ok.mp k).2.2]
  exact (exact_conclusions ..).2.2

structure Query where
  proposition : Proposition
  premises : Facts
  deriving ToJson, FromJson, Repr

def readClause (q : Query) : Except String Answer :=
  if q.proposition.effectText.isEmpty then .error "Missing conclusion"
  else .ok (evaluate q.proposition q.premises)
end TaxLaw.JointCondition

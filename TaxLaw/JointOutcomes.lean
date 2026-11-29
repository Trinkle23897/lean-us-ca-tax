import TaxLaw.ListedRule
import TaxLaw.ConditionProof
namespace TaxLaw.JointCondition
open Lean
open Conditional
open Lists (Checks Completes resolved combine)
def allows (v : Option Bool) (b : Bool) := v.all (· == b)

theorem possible_group (q : Bool) (xs : Checks) (b : Bool) :
    allows (combine q xs) b ↔ ∃ ys, Completes xs ys ∧ resolved q ys = b := by
  cases h : combine q xs with
  | none =>
    obtain ⟨a,c,k,j,d⟩ := Lists.disagreement q xs h
    suffices resolved q a = b ∨ resolved q c = b by
      simp [allows]
      rcases this with r|r
      · exact ⟨_,k,r⟩
      · exact ⟨_,j,r⟩
    cases e : resolved q a <;> cases l : resolved q c <;> cases b <;> simp_all
  | some p =>
    have all := (Lists.every_completion q xs p).1 h
    simp only [allows,Option.all_some,beq_iff_eq]
    constructor
    · intro eq
      exact ⟨_,Lists.fill xs true,(all _ (Lists.fill xs true)).trans eq⟩
    · rintro ⟨_,k,r⟩
      exact (all _ k).symm.trans r

-- First coordinate is the truth of the printed group, second the
-- truth of the complete consequence (including any negative verb).
abbrev Pair := Bool × Bool
def matrix (link : Conditional.Link) (group consequence : Option Bool) : List Pair :=
  [(false,false),(false,true),(true,false),(true,true)].filter fun p =>
    allows group p.1 && allows consequence p.2 &&
    admits (infer link .aboutConsequence p.1) p.2

def Model (q : Bool) (k : Conditional.Link) (xs : Checks) (known : Option Bool) (p : Pair) : Prop :=
  (∃ ys, Completes xs ys ∧ resolved q ys = p.1) ∧
  (∀ b, known = some b → p.2 = b) ∧ constrained k p.1 p.2

theorem all_models (q : Bool) (k : Conditional.Link) (xs : Checks) (known : Option Bool) (p : Pair) :
    p ∈ matrix k (combine q xs) known ↔ Model q k xs known p := by
  have both : p ∈ [(false,false),(false,true),(true,false),(true,true)] := by
    obtain ⟨a,b⟩ := p; cases a <;> cases b <;> simp
  have ext : allows known p.2 ↔ ∀ b, known = some b → p.2 = b := by
    cases known <;> simp [allows] <;> grind
  simp only [matrix,List.mem_filter,both,true_and,Bool.and_eq_true,possible_group,ext,
    possible_values,Possible,Model,and_assoc]

inductive Claim where
  | trueOnly | falseOnly | either | inconsistent
  deriving ToJson, Repr, DecidableEq

def readValues (vals : List Bool) : Claim :=
  if true ∈ vals then (if false ∈ vals then .either else .trueOnly)
  else if false ∈ vals then .falseOnly else .inconsistent

def permits : Claim → Bool → Bool
  | .trueOnly,b => b
  | .falseOnly,b => !b
  | .either,_ => true
  | .inconsistent,_ => false

theorem projected_values (vals : List Bool) (b : Bool) :
    permits (readValues vals) b ↔ b ∈ vals := by
  unfold readValues
  by_cases t : true ∈ vals <;> by_cases f : false ∈ vals <;> cases b <;> simp [t,f,permits]

structure Sheet where
  condition : Claim
  consequence : Claim
  possiblePairs : List Pair
  deriving Repr, DecidableEq, ToJson

def conclusions (q : Bool) (k : Conditional.Link) (xs : Checks) (other : Option Bool) : Sheet :=
  let ps := matrix k (combine q xs) other
  ⟨readValues (ps.map Prod.fst),readValues (ps.map Prod.snd),ps⟩

theorem exact_conclusions (q : Bool) (k : Conditional.Link) (xs : Checks) (e : Option Bool) :
    let r := conclusions q k xs e
    (∀ p, p ∈ r.possiblePairs ↔ Model q k xs e p) ∧
    (∀ b, permits r.condition b ↔ ∃ y, Model q k xs e (b,y)) ∧
    (∀ y, permits r.consequence y ↔ ∃ b, Model q k xs e (b,y)) := by
  simp only [conclusions,projected_values,List.mem_map,all_models]
  grind

theorem insufficient_without_converse (q : Bool) (xs : Checks) (yes : combine q xs = some true) :
    (conclusions q .necessary xs none).consequence = .either ∧
    (conclusions q .equivalent xs none).consequence = .trueOnly ∧
    (conclusions q .unlessCondition xs none).consequence = .either := by
  simp only [conclusions,yes]; decide

theorem failed_requirement (q : Bool) (xs : Checks) (no : combine q xs = some false) :
    (conclusions q .necessary xs none).consequence = .falseOnly ∧
    (conclusions q .sufficient xs none).consequence = .either ∧
    (conclusions q .unlessCondition xs none).consequence = .trueOnly ∧
    (conclusions q .necessary xs (some true)).consequence = .inconsistent := by
  simp only [conclusions,no]; decide
end TaxLaw.JointCondition

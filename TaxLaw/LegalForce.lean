import TaxLaw.ConditionProof
namespace TaxLaw.Norms
open Lean
/-! Local normative consequences. A permission by itself does
    not preclude a duty arising from another provision. Conduct
    can violate a duty. It cannot create the duty by itself. -/
inductive Force where
  | require | forbid | permit | excuse | affirm | deny
  deriving Repr,DecidableEq,FromJson,ToJson
inductive State where
  | required | optionalAction | forbidden | recognized | excluded
  deriving Repr,DecidableEq,FromJson,ToJson

def action : Force → Bool
  | .affirm | .deny => false
  | _ => true
def domain (f : Force) :=
  if action f then [State.required,.optionalAction,.forbidden] else [.recognized,.excluded]
def follows : Force → State → Bool
  | .require, .required | .forbid, .forbidden
  | .permit, .optionalAction | .permit, .required
  | .excuse, .optionalAction | .excuse, .forbidden
  | .affirm, .recognized | .deny, .excluded => true
  | _,_ => false
-- The allowed pair specifies performance and omission for conduct,
-- or true and false entries for prescribed legal treatment.
def accords (s : State) (entry : Bool) :=
  match s with
  | .required | .recognized => entry
  | .forbidden | .excluded => !entry
  | .optionalAction => true

def RuleOf (f : Force) (s : State) : Prop :=
  match f with
  | .require => accords s true ∧ ¬accords s false
  | .forbid => ¬accords s true ∧ accords s false
  | .permit => accords s true
  | .excuse => accords s false
  | .affirm => s = .recognized
  | .deny => s = .excluded
theorem acts_and_treatment (f : Force) (s : State) :
    follows f s ↔ s ∈ domain f ∧ RuleOf f s := by
  cases f <;> cases s <;> simp [domain,action,RuleOf,accords,follows]

def available : Option Bool → List Bool
  | some c => [c]
  | none => [false,true]
theorem possible_observations (v : Option Bool) (x : Bool) :
    x ∈ available v ↔ ∀ b, v = some b → x = b := by
  cases v <;> cases x <;> simp [available]

open Conditional
def candidates (f : Force) (k : Link) (premise : Option Bool) : List State :=
  (domain f).filter fun s => (available premise).any fun x =>
    admits (infer k .aboutConsequence x) (follows f s)

def PossibleState (f : Force) (k : Link) (premise : Option Bool) (s : State) : Prop :=
  s ∈ domain f ∧ ∃ x, (∀ b, premise = some b → x = b) ∧ constrained k x (follows f s)
theorem state_models (f : Force) (k : Link) (p : Option Bool) (s : State) :
    s ∈ candidates f k p ↔ PossibleState f k p s := by
  simp only [candidates,List.mem_filter,List.any_eq_true,possible_observations,
             Conditional.possible_values,Conditional.Possible,PossibleState]
theorem permission_open :
    candidates .permit .sufficient (some true) = [.required,.optionalAction] ∧
    candidates .excuse .sufficient (some true) = [.optionalAction,.forbidden] ∧
    candidates .forbid .sufficient (some true) = [.forbidden] ∧
    candidates .permit .necessary (some false) = [.forbidden] ∧
    candidates .require .necessary (some false) = [.optionalAction,.forbidden] := by decide +kernel
theorem unless_and_only_if (f : Force) :
    candidates f .necessary (some true) = domain f ∧
    candidates f .unlessCondition (some true) = domain f ∧
    candidates f .sufficient (some false) = domain f := by
  cases f <;> decide +kernel
end TaxLaw.Norms

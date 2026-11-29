import TaxLaw.LegalForce
namespace TaxLaw.Norms
open Lean
-- Claims may be combined only after identifying the SAME
-- act/treatment, subject, amount, date and jurisdiction, and
-- resolving precedence. The last rule need not override the first.
structure Charge where
  force : Force
  link : Conditional.Link
  trigger : Option Bool
  deriving DecidableEq, Repr, ToJson, FromJson
def survivors (q : Force) (xs : List Charge) :=
  (domain q).filter fun s => xs.all fun x => s ∈ candidates x.force x.link x.trigger
theorem joint_constraints (q : Force) (xs : List Charge) (s : State) :
    s ∈ survivors q xs ↔ s ∈ domain q ∧
      ∀ x ∈ xs, PossibleState x.force x.link x.trigger s := by
  simp [survivors,state_models]
theorem incompatible :
    survivors .permit [⟨.permit,.sufficient,some true⟩,⟨.require,.sufficient,some true⟩] = [.required] ∧
    survivors .permit [⟨.permit,.sufficient,some true⟩,⟨.forbid,.sufficient,some true⟩] = [] := by decide +kernel

inductive Answer where
  | yes | no | unresolved | conflict
  deriving Repr,DecidableEq,FromJson,ToJson
def outcome (ys : List Bool) : Answer :=
  if true ∈ ys then if false ∈ ys then .unresolved else .yes
  else if false ∈ ys then .no else .conflict

def agreesWith : Answer → Bool → Bool
  | .yes,v => v
  | .no,v => !v
  | .unresolved,_ => true
  | .conflict,_ => false
theorem attainable (ys : List Bool) (b : Bool) :
    agreesWith (outcome ys) b ↔ b ∈ ys := by
  cases b <;> unfold outcome <;> split <;> split <;> simp_all [agreesWith]
structure Result where
  conduct : Bool
  possibleStates : List State
  positiveEntryLawful : Answer
  omissionLawful : Answer
  assessmentOfObservedEntry : Option Answer
  deriving Repr,ToJson,DecidableEq
def verdict (xs : List State) (performed : Bool) := outcome (xs.map (accords · performed))
def report (f : Force) (xs : List State) (actual : Option Bool) : Result :=
  ⟨action f,xs,verdict xs true,verdict xs false,actual.map (verdict xs)⟩
theorem every_possible_result (f : Force) (xs : List State) (fact : Option Bool) :
    let r := report f xs fact
    (∀ b, agreesWith r.positiveEntryLawful b ↔ ∃ s ∈ xs, accords s true = b) ∧
    (∀ b, agreesWith r.omissionLawful b ↔ ∃ s ∈ xs, accords s false = b) ∧
    (∀ a, r.assessmentOfObservedEntry = some a ↔ ∃ done, fact = some done ∧
        ∀ b, agreesWith a b ↔ ∃ s ∈ xs, accords s done = b) := by
  have uniq (a c : Answer) (h : ∀ b, agreesWith a b ↔ agreesWith c b) : a=c := by
    have t := h true; have u := h false
    cases a <;> cases c <;> simp_all [agreesWith]
  have p (d b : Bool) : agreesWith (verdict xs d) b ↔ ∃ s ∈ xs, accords s d = b := by
    simp [verdict,attainable]
  refine ⟨p true,p false,fun a => ?_⟩
  simp only [report,Option.map_eq_some_iff]
  constructor
  · rintro ⟨x,h,rfl⟩; exact ⟨x,h,p x⟩
  · rintro ⟨x,h,q⟩;exact ⟨x,h,uniq _ _ (fun b => (p x b).trans (q b).symm)⟩

theorem authority_is_not_conduct (f : Force) (xs : List State) :
    (report f xs none).assessmentOfObservedEntry = none ∧
    (report f xs (some true)).possibleStates = (report f xs (some false)).possibleStates ∧
    verdict (candidates .permit .sufficient (some true)) false = .unresolved ∧
    verdict (candidates .require .sufficient (some true)) false = .no := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end TaxLaw.Norms

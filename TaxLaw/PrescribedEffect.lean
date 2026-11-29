import TaxLaw.AuthorityLanguage
namespace TaxLaw.Norms
open Lean
structure Rule where
  guard : Guard
  qualification : String
  quantifier : SubjectLead
  subject : String
  operator : Cue
  predicate : String
  deriving Repr,DecidableEq,ToJson,FromJson
def Rule.parts (r : Rule) : List String :=
  let main := [r.quantifier.text,r.subject," ",r.operator.text," ",r.predicate]
  match r.guard.place with
  | .none => main
  | .lead => [r.guard.text,r.qualification,", "] ++ main
  | .tail => main ++ [r.guard.text,r.qualification]
def Rule.render (r : Rule) := String.join r.parts
def Rule.valid (r : Rule) :=
  !r.subject.isEmpty && !r.predicate.isEmpty &&
  ((r.guard == .plain) == r.qualification.isEmpty) && (force r.quantifier r.operator).isSome

structure Facts where
  -- Includes confirming the actor, whether the issue is conduct
  -- or treatment, exact proposition, positive subject/negative
  -- scope, attachment and absence of other displacement.
  meaningScopeAndOtherExceptionsResolved : Bool
  namedConditionOrException : Option Bool
  observedActOrPositiveTreatment : Option Bool
  electionSought : Option Bool := none
  deriving Repr,DecidableEq,ToJson,FromJson
def predicateEvidence (r : Rule) (p : Facts) :=
  if r.guard == .plain then some true else p.namedConditionOrException
def Rule.election (r : Rule) := r.operator == .shallElection || r.operator == .mustElection
def ready (r : Rule) (p : Facts) :=
  p.meaningScopeAndOtherExceptionsResolved &&
    (r.guard != .plain || p.namedConditionOrException.isNone) &&
    (if r.election then p.electionSought == some true else p.electionSought.isNone)
def localReport (r : Rule) (x : Facts) (f : Force) :=
  report f (candidates f r.guard.link (predicateEvidence r x)) x.observedActOrPositiveTreatment
def decideLocal (r : Rule) (p : Facts) : Option Result :=
  if ready r p then (force r.quantifier r.operator).map (localReport r p) else none
def Delivers (r : Rule) (x : Facts) (result : Result) :=
  ready r x ∧ ∃ f, force r.quantifier r.operator = some f ∧
    result = localReport r x f ∧
    (∀ s, s ∈ result.possibleStates ↔ PossibleState f r.guard.link (predicateEvidence r x) s) ∧
    (∀ b, agreesWith result.positiveEntryLawful b ↔
      ∃ s, PossibleState f r.guard.link (predicateEvidence r x) s ∧ accords s true = b) ∧
    (∀ b, agreesWith result.omissionLawful b ↔
      ∃ s, PossibleState f r.guard.link (predicateEvidence r x) s ∧ accords s false = b)
theorem exact_situations (r : Rule) (x : Facts) (y : Result) :
    decideLocal r x = some y ↔ Delivers r x y := by
  cases h : ready r x <;> simp only [decideLocal,Delivers,h,Bool.false_eq_true,ite_false,
     ite_true,false_and,true_and,Option.map_eq_some_iff]
  · simp
  constructor
  · rintro ⟨f,a,rfl⟩
    have p := every_possible_result f (candidates f r.guard.link (predicateEvidence r x))
                                      x.observedActOrPositiveTreatment
    refine ⟨f,a,rfl,fun s => state_models ..,?_,?_⟩
    · simpa only [localReport,state_models] using p.1
    · simpa only [localReport,state_models] using p.2.1
  · rintro ⟨f,a,rfl,_⟩; exact ⟨f,a,rfl⟩

theorem only_resolved (r : Rule) (p : Facts) (y : Result) (ok : decideLocal r p = some y) :
    p.meaningScopeAndOtherExceptionsResolved ∧
    (r.guard = .plain → p.namedConditionOrException = none) ∧
    (p.observedActOrPositiveTreatment = none → y.assessmentOfObservedEntry = none) := by
  obtain ⟨h,f,_,rfl,_⟩ := (exact_situations ..).mp ok
  simp [ready] at h; simp [localReport,report]; grind
theorem no_election_duty (r : Rule) (x : Facts) (procedural : r.election)
    (notChosen : x.electionSought ≠ some true) : decideLocal r x = none := by
  simp [decideLocal,ready,procedural,notChosen]
end TaxLaw.Norms

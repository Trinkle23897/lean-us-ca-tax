import TaxLaw.Evidence

namespace TaxLaw.Exclusion
open TaxLaw.Evidence

/-! A deliberately small grammar for complete negative sentences.
    Reconstruct both the published words and the referenced address.
    The edition determines the address space. Resolving an address in
    it does not resolve effective dates or an incorporated IRC vintage. -/
structure Part where
  level : String
  label : String
  deriving BEq

structure Place where
  sectionNo : String
  parts : List Part

def Place.key (p : Place) :=
  "US:" ++ p.sectionNo ++ String.join (p.parts.map fun s => "/" ++ s.label)

def labels (xs : List Part) :=
  String.join (xs.map fun s => "(" ++ s.label ++ ")")

inductive Form where
  | named (capital : Bool) (description : String)
  | relative (level : String) (capital ofSection : Bool)
  | california (marker heading : String) (does : Bool)

structure Sentence where
  origin : Sum Place String
  destination : Place
  form : Form
  condition : String
  unlessText : String

def Sentence.key (s : Sentence) :=
  match s.origin with
  | .inl p => p.key
  | .inr ca => "CA:" ++ ca

def Sentence.subject (s : Sentence) : Option String := do
  let p := s.destination
  let numbered := p.sectionNo ++ labels p.parts
  match s.origin, s.form with
  | .inr _, .california marker description _ =>
    let heading := if description == "" then "" else ", relating to " ++ description ++ ","
    return marker ++ "Section " ++ numbered ++ " of the Internal Revenue Code" ++ heading
  | .inl _, .named cap description =>
    let note := if description == "" then "" else " (relating to " ++ description ++ ")"
    return (if cap then "Section " else "section ") ++ numbered ++ note
  | .inl k, .relative level capital ofSection =>
    let base := if ofSection then [] else k.parts.takeWhile (·.level != level)
    if !ofSection && (p.sectionNo != k.sectionNo || base == k.parts) then none
    if p.parts.take base.length != base then none
    let tail := p.parts.drop base.length
    if (← tail.head?).level != level then none
    return (if capital then level.capitalize else level) ++ " " ++ labels tail ++
      (if ofSection then " of section " ++ p.sectionNo else "")
  | _,_ => none

def Sentence.render (s : Sentence) : Option String := do
  let negative := match s.form with
    | .california _ _ true => " does not apply"
    | _ => " shall not apply"
  let trigger := if s.condition == "" then "" else " " ++ s.condition
  let exception := if s.unlessText == "" then "" else " unless " ++ s.unlessText
  return (← s.subject) ++ negative ++ trigger ++ exception ++ "."

/-- Each compiled instance is inhabited only with evidence for all three
    equalities. The external reader checks the law books and both SHA-256s. -/
structure Quoted where
  source : Anchor
  target : Anchor
  words : String
  rule : Sentence
  sameFrom : rule.key = source.key
  sameTo : rule.destination.key = target.key
  sameSentence : rule.render = some words

/-- Some false denies one premise. None leaves it open. Nothing in a
    negative sentence grants a deduction when exclusion fails. -/
inductive Verdict where
  | noInference | unresolved | excludedHere
  deriving Repr, DecidableEq

def decideEffect (active whenHolds exception override : Option Bool) : Verdict :=
  if active = some false ∨ whenHolds = some false ∨ exception = some true ∨ override = some true then
    .noInference
  else if active = some true ∧ whenHolds = some true ∧ exception = some false ∧ override = some false then
    .excludedHere
  else .unresolved

theorem exclusion_iff (a b c d : Option Bool) :
    decideEffect a b c d = .excludedHere ↔
      a = some true ∧ b = some true ∧ c = some false ∧ d = some false := by
  unfold decideEffect; split <;> (try split) <;> grind

theorem missing_context (w e o : Option Bool) :
    decideEffect none w e o ≠ .excludedHere := by simp [exclusion_iff]

theorem express_exception (a w o : Option Bool) :
    decideEffect a w (some true) o = .noInference := by simp [decideEffect]

structure Interpretation where
  operative : Nat → Anchor → Anchor → Prop
  satisfied : Nat → Anchor → String → Prop
  superseded : Nat → Anchor → Prop

def trigger (q : Quoted) (w : Interpretation) (y : Nat) : Prop :=
  q.rule.condition = "" ∨ w.satisfied y q.source q.rule.condition
def exception (q : Quoted) (w : Interpretation) (y : Nat) : Prop :=
  q.rule.unlessText ≠ "" ∧ w.satisfied y q.source q.rule.unlessText

structure Finding (p : Prop) where
  value : Option Bool
  yes : value = some true → p
  no : value = some false → ¬p

structure Dossier (q : Quoted) (w : Interpretation) (year : Nat) where
  active : Finding (w.operative year q.source q.target)
  fact : Finding (trigger q w year)
  excepts : Finding (exception q w year)
  higher : Finding (w.superseded year q.source)

def blocks (q : Quoted) (w : Interpretation) (y : Nat) (f : Dossier q w y) : Option (Anchor × Anchor) :=
  if decideEffect f.active.value f.fact.value f.excepts.value f.higher.value = .excludedHere then
    some (q.source, q.target)
  else none

/-- No converse and no transfer of legal force to another jurisdiction.
    Evidence is relative to a supplied interpretation of all premises. -/
theorem sound (q : Quoted) (w : Interpretation) (y : Nat) (f : Dossier q w y)
    (a b : Anchor) (result : blocks q w y f = some (a,b)) :
    a = q.source ∧ b = q.target ∧ w.operative y a b ∧ trigger q w y ∧
      ¬exception q w y ∧ ¬w.superseded y a := by
  unfold blocks at result
  split at result
  · rename_i h
    cases Option.some.inj result
    obtain ⟨ha, hb, hc, hd⟩ := (exclusion_iff _ _ _ _).mp h
    exact ⟨rfl,rfl,f.active.yes ha,f.fact.yes hb,f.excepts.no hc,f.higher.no hd⟩
  · contradiction

end TaxLaw.Exclusion

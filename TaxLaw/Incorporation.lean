import TaxLaw.Exclusion
import TaxLaw.Whole

namespace TaxLaw.Incorporation
open Evidence

/-! References into Title 26. A number or chapter is an address, not a
    vintage. Chapters below are of Subtitle A, Chapter 1. Positions and
    legal force at the specified date require independent evidence. -/
inductive Regime | individual | corporation | federal
  deriving Repr, DecidableEq, Lean.ToJson

structure Address where
  number : String
  labels : List String
  path : List String
  deriving Repr, Lean.ToJson, DecidableEq

def Address.key (a : Address) := "US:" ++ a.number ++ String.join (a.labels.map ("/" ++ ·))

inductive Reference
  | specific (number : String) (labels : List String) (also : Option String)
  | branch (subchapter part : String)

def parens (xs : List String) := String.join (xs.map ("(" ++ · ++ ")"))

def Reference.print : Reference → String
  | .specific n ls more =>
    "Section " ++ n ++ parens ls ++ (more.map (fun l => " and (" ++ l ++ ")")).getD ""
  | .branch sub part =>
    (if part.isEmpty then "" else "Part " ++ part ++ " of ") ++
    "Subchapter " ++ sub ++ " of Chapter 1 of Subtitle A"

def Reference.contains (r : Reference) (a : Address) : Bool :=
  match r with
  | .specific n ls more => n == a.number &&
    (a.labels.take ls.length == ls || more.any fun l => a.labels.head? == some l)
  | .branch sub part =>
    let above := ["Subtitle A","CHAPTER 1","Subchapter " ++ sub]
    let path := if part.isEmpty then above else above ++ ["PART " ++ part]
    a.path.take path.length == path

/-- RTC §§17024.5(a)(1)(P)–(Q), 23051.5(a)(1). Limited here to
    2015–25. The IRC reference is by enactment date, NOT return year. -/
def specified (year : Nat) (express2015 : Bool) : Option Nat :=
  if 2015 ≤ year ∧ year ≤ 2025 then
    some (if express2015 || year < 2025 then 20150101 else 20250101)
  else none

theorem vintage_boundary :
    specified 2024 false = some 20150101 ∧ specified 2025 false = some 20250101 ∧
    specified 2025 true = some 20150101 ∧ specified 2026 false = none := by decide

structure Sentence where
  marker : String
  reference : Reference
  description : String
  express2015 : Bool

def Sentence.print (p : Sentence) :=
  p.marker ++ p.reference.print ++ " of the Internal Revenue Code, relating to " ++
  p.description ++ (if p.express2015 then ", as it read on January 1, 2015" else "") ++
  ", shall apply, except as otherwise provided."

structure Adoption where
  source : Anchor
  regime : Regime
  rule : Sentence
  words : String
  sameSentence : rule.print = words
  state : regime ≠ .federal

/-- A complete context supplies verified facts for THIS application of a
    particular source. Priority and vintage can also be left unknown. -/
structure Context where
  regime : Regime
  address : Address
  confirmedDate : Option Nat
  operative : Anchor → Bool
  holds : Anchor → String → Bool
  higher : Anchor → Option Bool

inductive Directive
  | adopt (a : Adoption)
  | deny (r : Regime) (n : Exclusion.Quoted)

def Directive.source : Directive → Anchor
  | .adopt a => a.source
  | .deny _ n => n.source

def Directive.words : Directive → String
  | .adopt a => a.words
  | .deny _ n => n.words

def Directive.regime : Directive → Regime
  | .adopt a => a.regime
  | .deny r _ => r

def applies (s : Directive) (x : Context) : Bool :=
  x.regime == s.regime && x.operative s.source &&
  match s with
  | .adopt a => a.rule.reference.contains x.address
  | .deny _ n => x.address.key == n.target.key &&
    (n.rule.condition.isEmpty || x.holds n.source n.rule.condition)

def exception (s : Directive) (x : Context) : Bool :=
  x.higher s.source == some true ||
  match s with
  | .adopt _ => false
  | .deny _ n => !n.rule.unlessText.isEmpty && x.holds n.source n.rule.unlessText

inductive Effect
  | outside | yields | reviewPriority | reviewEdition | refer (date : Nat) | excludedHere
  deriving Repr, DecidableEq, Lean.ToJson

def ordinary (s : Directive) (x : Context) : Effect :=
  if (x.higher s.source).isNone then .reviewPriority else
  match s with
  | .deny _ _ => .excludedHere
  | .adopt a =>
    match specified 2025 a.rule.express2015 with
    | some day => if x.confirmedDate = some day then .refer day else .reviewEdition
    | none => .reviewEdition

def evaluate (s : Directive) (x : Context) : Effect :=
  if applies s x then (if exception s x then .yields else ordinary s x) else .outside

theorem branches (s : Directive) (x : Context) :
    Rules.Clauses (applies s x = true) (exception s x = true)
      .outside (ordinary s x) .yields (evaluate s x) := by
  unfold Rules.Clauses evaluate
  grind

theorem edition_required (p : Adoption) (x : Context) (d : Nat)
    (h : evaluate (.adopt p) x = .refer d) :
    x.confirmedDate = some d ∧ specified 2025 p.rule.express2015 = some d ∧
      x.regime = p.regime ∧ x.higher p.source = some false ∧ p.rule.reference.contains x.address := by
  cases ho : x.higher p.source with
  | none => simp [evaluate,ordinary,Directive.source,ho] at h; grind
  | some b =>
    cases b <;> simp [evaluate,applies,exception,ordinary,Directive.source,Directive.regime,ho] at h
    all_goals grind

theorem wrong_regime (s : Directive) (x : Context) (h : x.regime ≠ s.regime) :
    evaluate s x = .outside := by simp [evaluate,applies,h]

/-- The recorded scope, locator and chapter match. This is a candidate
    conflict, not evidence that the two clauses govern the same event. -/
structure Overlap where
  base : Adoption
  denial : Exclusion.Quoted
  regime : Regime
  address : Address
  sameScope : regime = base.regime
  included : base.rule.reference.contains address
  sameTarget : address.key = denial.target.key

/-- Resolve exactly the queried address. The absence of a known
    denial is insufficient to set higher in the general rule to false. -/
def paired (o : Overlap) (x : Context) : Effect :=
  if x.address ≠ o.address then .outside else
  match evaluate (.deny o.regime o.denial) x with
  | .excludedHere => .excludedHere
  | .reviewPriority => .reviewPriority
  | .yields => .yields
  | _ => evaluate (.adopt o.base) x

theorem special_governs (o : Overlap) (x : Context) (location : x.address = o.address)
    (system : x.regime = o.regime) (active : x.operative o.denial.source)
    (fact : o.denial.rule.condition.isEmpty || x.holds o.denial.source o.denial.rule.condition)
    (notExcepted : exception (.deny o.regime o.denial) x = false)
    (clear : x.higher o.denial.source = some false) :
    o.base.rule.reference.contains x.address = true ∧ paired o x = .excludedHere := by
  have triggered : applies (.deny o.regime o.denial) x = true := by
    simp [applies, Directive.source, Directive.regime, system, active, location, o.sameTarget, fact]
  exact ⟨location ▸ o.included, by
    simp [paired,evaluate,ordinary,location,triggered,notExcepted,Directive.source,clear]⟩

theorem no_corporate_import (o : Overlap) (x : Context) (corp : x.regime = .corporation)
    (personal : o.regime = .individual) : paired o x = .outside := by
  have n : x.regime ≠ o.regime := by simp [corp,personal]
  have a := wrong_regime (.deny o.regime o.denial) x n
  have b := wrong_regime (.adopt o.base) x (by simpa [Directive.regime, ← o.sameScope] using n)
  simp [paired,a,b]

/-- A version whose entire normalized operative body is one directive.
    Heading, history and time notes are still bound by the version digest.
    The reading cannot become a whole-section certificate without a basis. -/
structure Single where
  version : Anchor
  law : Directive
  operativeBody : List (String × String)
  exactKey : law.source.key = if law.regime = .federal then version.key else version.key ++ "/0"
  exhaustive : operativeBody = [(law.source.key,law.words)]

def model (p : Single) : Whole.Specification where
  Case := Context
  Effect := Effect
  applies := fun x => applies p.law x = true
  exception := fun x => exception p.law x = true
  outside := fun _ => .outside
  ordinary := ordinary p.law
  special := fun _ => .yields

def draft (p : Single) : Whole.Draft :=
  ⟨p.version,2025,model p,evaluate p.law,branches p.law⟩

end TaxLaw.Incorporation

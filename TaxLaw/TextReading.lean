import TaxLaw.CheckConstruction
import TaxLaw.StatutoryProof

namespace TaxLaw.TextReading
open StatutoryCheck CheckConstruction

/-- An independently transcribed question about a particular section.
    Some false is a negative answer to the question. None means that
    this section does not speak to it. -/
structure Reading (X E : Type) where
  words : List String
  answer : X → Option E

def conclude {E : Type} : Option E → Outcome E
  | none => .outside
  | some v => .ordinary v

def Confirms (s : Site) (id : Evidence.Anchor)
    (r : Reading s.rule.Facts s.rule.Effect) : Prop :=
  s.anchor = id ∧ s.paragraphs.map Paragraph.text = r.words ∧
    ∀ x, s.rule.run x = conclude (r.answer x)

variable {s : Site} {id : Evidence.Anchor} {r : Reading s.rule.Facts s.rule.Effect}

theorem effect_iff (h : Confirms s id r) (x : s.rule.Facts) (y : Outcome s.rule.Effect) :
    s.rule.law x y ↔ conclude (r.answer x) = y := by
  rw [← s.rule.agrees, h.2.2 x]

/-- An express answer selects the ordinary branch. The scope is the
    question transcribed here and the facts encoded in x. -/
theorem branches (h : Confirms s id r) (x : s.rule.Facts) :
    (s.rule.applies x ↔ (r.answer x).isSome) ∧
      ¬s.rule.exception x ∧ ∀ why, s.rule.run x ≠ .needs why := by
  simp only [Rule.applies, Rule.exception, effect_iff h, h.2.2 x]
  cases r.answer x <;> simp [conclude]

structure Report where
  anchor : Evidence.Anchor
  lemma : String
  yearBasis : String
  scope : String
  sources : List String
  deriving Lean.ToJson

def report (_ : Confirms s id r) (lemma : Lean.Name)
    (yearBasis scope : String) (sources : List String) : Report :=
  ⟨id,lemma.toString,yearBasis,scope,sources⟩

/-- Apply 26 USC §7806(a) to an entire list of "For ... see ..." clauses.
    Testing the referred law itself is outside this question. An outdated
    number in a heading or reference cannot fix the law at the destination. -/
def references (routes : List (String × String)) : Reading ReferenceUse Citation where
  words := routes.map (fun (topic, target) => "For " ++ topic ++ " see " ++ target ++ ".")
  answer x :=
    if x.evaluatingTargetItself then none
    else routes[x.position]?.map (fun p => ⟨p.2, false⟩)

theorem read_references (routes : List (String × String)) (x : ReferenceUse) :
    navigate (routes.map (fun p => Pointer.mk p.1 p.2)) x =
      conclude ((references routes).answer x) := by
  have authority : ConstructionLaw.independent .seeWithinTitle = some false := rfl
  cases target : x.evaluatingTargetItself <;> cases found : routes[x.position]? <;>
    simp [navigate, references, conclude, authority, target, found]

/-- The verbs determine which of the three express uses is authorized.
    Typography and the location of the legal unit are checked separately. -/
inductive Verb
  | known | shallBeKnown | mayCite | knownMayCite | shallBeKnownMayCite
  | shallBeKnownMayCiteCommas | shallRefer
  deriving DecidableEq

def Verb.phrase : Verb → String
  | .known => "is known as"
  | .shallBeKnown => "shall be known as"
  | .mayCite => "may be cited as"
  | .knownMayCite => "is known and may be cited as"
  | .shallBeKnownMayCite => "shall be known and may be cited as"
  | .shallBeKnownMayCiteCommas => "shall be known, and may be cited, as"
  | .shallRefer => "shall be known as and referred to as"

def Verb.expresses (v : Verb) : Use → Bool
  | .assignedName => v != .mayCite
  | .permissionToCite => match v with
    | .known | .shallBeKnown | .shallRefer => false
    | _ => true
  | .requiredReference => v == .shallRefer

inductive Punctuation
  | unquoted | insideQuotes | outsideQuotes

def Punctuation.printed (p : Punctuation) (name : String) : String :=
  match p with
  | .unquoted => name ++ "."
  | .insideQuotes => "“" ++ name ++ ".”"
  | .outsideQuotes => "“" ++ name ++ "”."

def naming (unit referent : String) (verb : Verb) (article : Bool)
    (name : String) (punctuation : Punctuation) : Reading Use Title where
  words := [unit ++ " " ++ verb.phrase ++ (if article then " the " else " ") ++
    punctuation.printed name]
  answer use := if verb.expresses use then some ⟨referent,name⟩ else none

end TaxLaw.TextReading

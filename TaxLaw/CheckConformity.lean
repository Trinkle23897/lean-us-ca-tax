import TaxLaw.CheckEffective
import TaxLaw.CheckAlternatives
import TaxLaw.ConstructionRules

namespace TaxLaw.CheckConformity
open StatutoryCheck ConstructionLaw CheckEffective California Lean

/-- A state provision referring to federal law, and a proposed enactment
    within that reference. Operative dates can differ from enactment. -/
structure Amendment where
  enactment : Date
  reference : Conform.Reference
  kind : Conform.Kind
  expressTreatment : Conform.Treatment
  yearBegins : Date
  event : Date
  operativePeriod : Window
  deriving Repr, ToJson, FromJson

def calendar (x : Amendment) : ChangeFacts :=
  ⟨.other,.other,0,x.enactment,x.yearBegins,x.event,.express x.operativePeriod⟩

def test (x : Amendment) : Conform.Test :=
  let yes := (x.operativePeriod.compare (calendar x)).reaches
  ⟨x.yearBegins,x.enactment,some true,some yes,x.kind,x.reference,x.expressTreatment⟩

def code (co : Bool) : Code := if co then .relatedC else .specifiedC

inductive Query where
  | amendment (ofReferredLaw : Amendment)
  | construction (interpret : Question)
  deriving Repr, FromJson, ToJson

def further : Outcome Reply :=
  .needs "Identify the referred provision, special rule, operative dates or construction question."

def allowedQuestion : Question → Bool
  | .version y => y == 2025
  | .significance _ | .omit _ | .validReg _ | .choice _ | .statute _ | .word _
  | .incomeMeasure _ | .whichChapter _ => true
  | _ => false

def run (co : Bool) : Query → Outcome Reply
  | .amendment x =>
    if !usable (calendar x) then further
    else .ordinary (.enacted (Conform.readVersion co (test x)))
  | .construction q =>
    if allowedQuestion q then liftAnswer (findRule (code co) q).result .ordinary further else further

def reading (co : Bool) (q : Query) (v : Outcome Reply) : Prop :=
  match q with
  | .amendment x =>
    (¬usable (calendar x) ∧ v = further) ∨ (usable (calendar x) ∧
      ∃ a : Effect, Reaches (calendar x) x.operativePeriod a ∧ ∃ t : Conform.Test,
        t = ⟨x.yearBegins,x.enactment,some true,some a.reaches,x.kind,x.reference,x.expressTreatment⟩ ∧
        liftLaw (findRule (code co) (.enacted t)).permits .ordinary further v)
  | .construction z =>
    (allowedQuestion z ∧ liftLaw (findRule (code co) z).permits .ordinary further v) ∨
    (¬allowedQuestion z ∧ v = further)

theorem conformity_agrees (co : Bool) (q : Query) (v : Outcome Reply) :
    run co q = v ↔ reading co q v := by
  have h (z : Question) := lift_agrees _ _ Outcome.ordinary further v (findRule (code co) z).correct
  cases q
  case construction z => cases yes:allowedQuestion z <;> simp [run,reading,yes,← h,eq_comm]
  case amendment x =>
    simp only [reading, ← window_agrees, exists_eq_left', exists_eq_left, ← h]
    cases yes:usable (calendar x)
    · simp [run,yes,eq_comm]
    · simp only [yes, not_true_eq_false, false_and, true_and, false_or, run,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases co <;> rfl

theorem applicability (co : Bool) (x : Amendment) :
    run co (.amendment x) = .ordinary (.enacted .appliesSubjectToModifications) ↔
    usable (calendar x) ∧ AppliesByReference co (test x) := by
  cases h:usable (calendar x) <;> simp [run, h, further, code_is_adopted]

def conformity (co : Bool) : Rule :=
  rule (reading co) (run co) (conformity_agrees co)
    (.amendment ⟨⟨2025,7,4⟩,.ordinary,.codified,.ordinary,⟨2025,1,1⟩,⟨2025,9,30⟩,annual 2025⟩)

inductive Formula where
  | shallApply | shallNotApply | doesNotApply
  deriving DecidableEq

structure Target where
  number : String
  labels : List String
  deriving Repr, FromJson, ToJson, DecidableEq

structure Directive where
  part : Part
  target : Target
  gloss : String
  formula : Formula

def Directive.sentence (s : Directive) :=
  "Section " ++ s.target.number ++ Incorporation.parens s.target.labels ++
  " of the Internal Revenue Code" ++ s.gloss ++ match s.formula with
    | .shallApply => " shall apply."
    | .shallNotApply => " shall not apply."
    | .doesNotApply => " does not apply."

inductive Instruction where
  | barred (target : Target)
  | incorporatedWithStateModifications (target : Target) (through : Date)
  deriving Repr, ToJson, DecidableEq

structure ReferenceQuery where
  regime : Part
  reference : Target
  deriving Repr, FromJson, ToJson

/-- Determine the incorporation instruction for the exact address in
    the state section. Substitution, annual operation and exceptions in
    the incorporated provision are evaluated separately. -/
def address (s : Directive) (x : ReferenceQuery) : Outcome Instruction :=
  if s.part != x.regime || s.target != x.reference then .outside
  else if s.formula ≠ .shallApply then .ordinary (.barred s.target)
  else .ordinary (.incorporatedWithStateModifications s.target ⟨2025,1,1⟩)

def direction (s : Directive) (x : ReferenceQuery) (v : Outcome Instruction) : Prop :=
  ((x.regime ≠ s.part ∨ x.reference ≠ s.target) ∧ v = .outside) ∨
  (x.regime = s.part ∧ x.reference = s.target ∧
    ((s.formula ∈ [.shallNotApply,.doesNotApply] ∧ v = .ordinary (.barred x.reference)) ∨
     (s.formula = .shallApply ∧ ∃ d, Construction.specifiedDate 2025 = some d ∧
        v = .ordinary (.incorporatedWithStateModifications x.reference d))))

theorem address_agrees (s : Directive) (x : ReferenceQuery) (v : Outcome Instruction) :
    address s x = v ↔ direction s x v := by
  have d : Construction.specifiedDate 2025 = some ⟨2025,1,1⟩ := by decide +kernel
  cases h : s.formula <;> simp [address, direction, d, h] <;> grind

def prescription (s : Directive) : Rule :=
  rule (direction s) (address s) (address_agrees s) ⟨s.part,s.target⟩

end TaxLaw.CheckConformity

import TaxLaw.PurposeHeading
namespace TaxLaw.Subclauses
open Lean
-- Paths for US units follow the ordinary subsection, paragraph,
-- subparagraph, clause and subclause convention. No slash inside
-- a path segment. Nonstandard labels must be examined separately.
def digitsOnly (s : String) := !s.isEmpty && s.toList.all Char.isDigit
def normal (level : Nat) (label : String) :=
  !label.isEmpty && (match level with
  | 0 => label.toList.all (fun c => c.isLower)
  | 1 => digitsOnly label
  | 2 => label.toList.all (fun c => c.isUpper)
  | 3 => label.toList.all (fun c => ['i','v','x'].contains c)
  | 4 => label.toList.all (fun c => ['I','V','X'].contains c)
  | _ => label.toList.all Char.isAlphanum)
def conventional (s : Place) :=
  if s.key.startsWith "US:" then s.path.zipIdx.all (fun (c,i) => normal i c)
  else if s.key.startsWith "CA:" then s.path == [toString s.position]
  else false
def standardTarget (h : Heading) :=
  conventional h.source && (!h.purpose.named.isSome ||
    (h.purpose.level != .sectionLaw && normal (h.purpose.level.depth-1) (h.purpose.named.getD "")))

structure Hop where
  heading : Heading
  target : Place
  operativeIncludingOverrides : Option Bool
  deriving ToJson,FromJson,Repr,DecidableEq
def link (fromPoint : Place) (step : Hop) :=
  if step.heading.owns fromPoint && standardTarget step.heading &&
      conventional fromPoint && conventional step.target then
    reaches step.heading.purpose step.heading.source step.target
  else .unresolved

-- The next source is the actual use resulting from the last step.
-- An empty suffix is only an identity. Public requests must supply
-- at least one step and identify their intended final use.
def route (current last : Place) : List Hop → Bool
  | [] => current == last
  | s::ss => link current s == .inside && s.operativeIncludingOverrides == some true &&
      route s.target last ss
def Authorized (s : Place) (t : Hop) := t.heading.owns s ∧ standardTarget t.heading ∧
  conventional s ∧ conventional t.target ∧ Supports t.heading.purpose t.heading.source t.target ∧
    t.operativeIncludingOverrides = some true
inductive Allowed (last : Place) : Place → List Hop → Prop where
  | done : Allowed last last []
  | via : Authorized current h → Allowed last h.target hs → Allowed last current (h::hs)
theorem first_use (s : Place) (t : Hop) :
    link s t = .inside ∧ t.operativeIncludingOverrides = some true ↔ Authorized s t := by
  simp only [link,Authorized,← within_purpose,Bool.and_eq_true]
  grind
theorem all_purposes (path : List Hop) (s t : Place) :
    route s t path ↔ Allowed t s path := by
  induction path generalizing s with
  | nil =>
    simp only [route,beq_iff_eq]
    constructor
    · intro h; subst s;exact .done
    · intro a;cases a;rfl
  | cons h hs ih =>
    rw [route,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,first_use,ih]
    exact ⟨fun v => .via v.1 v.2,fun v => by cases v; constructor <;> assumption⟩
theorem same_edition (routeOk : Allowed t s path) :
    s.anchor = t.anchor ∧ ∀ h ∈ path, h.operativeIncludingOverrides = some true := by
  induction routeOk with
  | done => simp
  | via src tail ih =>
    obtain ⟨origin,_,_,_,⟨eq,_⟩,ok⟩ := src
    simp only [Heading.owns,Bool.and_eq_true,same_iff] at origin
    grind
end TaxLaw.Subclauses

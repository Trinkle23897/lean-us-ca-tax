import TaxLaw.PurposeRoute
namespace TaxLaw.Subclauses
open Lean
open Paragraphs
structure Path where
  first : Place
  last : Place
  applications : List Hop
  deriving Repr,ToJson,FromJson,DecidableEq
def Path.accept (q : Path) :=
  !q.applications.isEmpty && route q.first q.last q.applications
def Path.printed (q : Path) (page : Page) :=
  q.first.atPage page ∧ q.last.atPage page ∧
  ∀ h ∈ q.applications, h.heading.bound page ∧ h.target.atPage page

theorem accepted (q : Path) :
    q.accept ↔ q.applications ≠ [] ∧ Allowed q.last q.first q.applications := by
  simp [Path.accept,all_purposes]
theorem no_skip (q : Path) (t : Hop) (slot : t ∈ q.applications)
    (missing : t.operativeIncludingOverrides ≠ some true) : ¬q.accept :=
  fun ok => missing ((same_edition ((accepted _).mp ok).2).2 t slot)

def withPurpose (q : Path) (rule : Quoted.Piece) (facts : Quoted.Facts) :=
  Quoted.interpret rule (if q.accept then some true else none) facts
theorem from_printed (q : Path) (page : Page) (identifies : q.printed page)
    (mark : Quoted.Mark) (wherePrinted : page.body[q.first.position]? = some mark.line)
    (facts : Quoted.Facts) (effect : Quoted.Outcome) :
    page.body[q.first.position]? = some (q.first.locator,mark.before++mark.piece.render++mark.after) ∧
    (withPurpose q mark.piece facts = .resolved effect ↔
      q.applications ≠ [] ∧ Allowed q.last q.first q.applications ∧ Quoted.Supports mark.piece facts effect) := by
  have place := identifies.1.2
  rw [wherePrinted] at place
  have text := Quoted.bound_effect mark page.body q.first.position wherePrinted
  constructor
  · simpa [show mark.locator = q.first.locator by simpa [Quoted.Mark.line] using place] using text.1
  · unfold withPurpose;rw [text.2];simp [accepted,and_assoc]

def inspectSteps (start : Place) : List Hop → List Extent
  | [] => []
  | x::xs => link start x :: inspectSteps x.target xs
structure Invocation where
  use : Path
  initialRule : Option (Quoted.Piece × Quoted.Facts)
  deriving Repr,ToJson,FromJson
structure Review where
  directSupport : List Extent
  allStepsConfirmed : Bool
  localInference : Option Quoted.Result
  deriving Repr,ToJson
def assess (x : Invocation) : Review :=
  ⟨inspectSteps x.use.first x.use.applications,x.use.accept,
     x.initialRule.map fun (r,f) => withPurpose x.use r f⟩
theorem insufficient (q : Path) (m : Quoted.Mark) (x : Quoted.Facts)
    (unapproved : ¬q.accept) :
    (assess ⟨q,some (m.piece,x)⟩).localInference = some .review := by
  simp [assess,withPurpose,unapproved,Quoted.interpret]
end TaxLaw.Subclauses

import TaxLaw.PurposeEvidence
namespace TaxLaw.Subclauses
open Lean
-- Do not skip an express inner qualification in order to obtain
-- a more favorable answer from the outer one. Overlapping,
-- incomparable or competing same-level qualifications block routing.
def nearer (inner outer : Heading) :=
  inner == outer || (outer.source.position < inner.source.position && inner.past ≤ outer.past)
def nearest (catalogue : List Heading) (s : Place) (h : Heading) :=
  catalogue.contains h && h.owns s &&
    catalogue.all (fun other => !other.owns s || nearer h other)

theorem nearest_iff (cat : List Heading) (s : Place) (h : Heading) :
    nearest cat s h ↔ h ∈ cat ∧ h.owns s ∧ ∀ a ∈ cat, a.owns s →
      h = a ∨ a.source.position < h.source.position ∧ h.past ≤ a.past := by
  simp [nearest,nearer];grind
theorem one_nearest (c : List Heading) (s : Place) (a b : Heading)
    (aOk : nearest c s a) (bOk : nearest c s b) : a = b := by
  have x := (nearest_iff ..).mp aOk
  have y := (nearest_iff ..).mp bOk
  grind
def orderAt (cat : List Heading) (s : Place) : List Hop → Bool
  | [] => true
  | a::rest => nearest cat s a.heading && orderAt cat a.target rest
def ordered (cat : List Heading) (q : Path) := orderAt cat q.first q.applications

theorem every_step (c : List Heading) (s : Place) (steps : List Hop) (o : orderAt c s steps) :
    ∀ x ∈ steps, x.heading ∈ c := by
  induction steps generalizing s with
  | nil => simp
  | cons a rest ih =>
    have terms := (Bool.and_eq_true ..).mp o
    have ok := (nearest_iff ..).mp terms.1
    simp [ok.1]; exact ih a.target terms.2

structure IndexedUse where
  catalogue : List Heading
  question : Invocation
  deriving Repr,ToJson,FromJson
def inspect (x : IndexedUse) : Review :=
  let res := assess x.question
  if ordered x.catalogue x.question.use then res
  else {res with allStepsConfirmed := false, localInference := res.localInference.map fun _ => .review}

theorem controlled (c : List Heading) (q : Path) (m : Quoted.Mark) (f : Quoted.Facts)
    (v : Quoted.Outcome) :
    (inspect ⟨c,⟨q,some (m.piece,f)⟩⟩).localInference = some (.resolved v) ↔
      ordered c q ∧ q.applications ≠ [] ∧ Allowed q.last q.first q.applications ∧
      Quoted.Supports m.piece f v := by
  cases h : ordered c q <;> simp [inspect,h,assess,withPurpose,(Quoted.marked m _ _ _).1,accepted,and_assoc]
end TaxLaw.Subclauses

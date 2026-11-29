import TaxLaw.ReferenceProof
namespace TaxLaw.Subclauses
open Lean
/-- An express statement of purpose. A failure to match it does not
    bar use of the provision on other, independent authority. -/
inductive Opening where | forPurposes | forThePurposes | asUsed | inApplying
  deriving ToJson,FromJson,Repr,DecidableEq
def Opening.text : Opening → String
  | .forPurposes => "For purposes of "
  | .forThePurposes => "For the purposes of "
  | .asUsed => "As used in "
  | .inApplying => "In applying "
inductive Level where
  | sectionLaw | subsection | subdivision | paragraph | subparagraph | clause | subclause
  deriving ToJson,FromJson,Repr,DecidableEq
def Level.text : Level → String
  | .sectionLaw => "section"
  | .subsection => "subsection"
  | .subdivision => "subdivision"
  | .paragraph => "paragraph"
  | .subparagraph => "subparagraph"
  | .clause => "clause"
  | .subclause => "subclause"
def Level.depth : Level → Nat
  | .sectionLaw => 0
  | .subsection | .subdivision => 1
  | .paragraph => 2
  | .subparagraph => 3
  | .clause => 4
  | .subclause => 5
structure Purpose where
  opening : Opening
  level : Level
  named : Option String
  deriving ToJson,FromJson,Repr,DecidableEq
def Purpose.caption (p : Purpose) :=
  match p.named with
  | none => p.opening.text ++ "this " ++ p.level.text
  | some x => p.opening.text ++ p.level.text ++ " (" ++ x ++ ")"
abbrev Labels := List String

-- Label sequences must be established at the two printed locations.
-- An express sibling keeps the unchanged outer labels. No guessing
-- a missing parent or recursing into a case with shorter ancestry.
def Purpose.region (p : Purpose) (source : Labels) : Option Labels :=
  let depth := p.level.depth
  match p.named with
  | none => if depth ≤ source.length then some (source.take depth) else none
  | some label =>
    if depth > 0 && label != "" && depth-1 ≤ source.length then
      some (source.take (depth-1) ++ [label]) else none

theorem here_region (p : Purpose) (s d : Labels) (h : p.named = none) :
    p.region s = some d ↔ p.level.depth ≤ s.length ∧ d = s.take p.level.depth := by
  simp [Purpose.region,h,eq_comm]
theorem same_parent (p : Purpose) (s d : Labels) (h : p.named = some label) :
    p.region s = some d ↔ 0 < p.level.depth ∧ label ≠ "" ∧ p.level.depth-1 ≤ s.length ∧
      d = s.take (p.level.depth-1) ++ [label] := by
  simp [Purpose.region,h,and_assoc];grind
theorem exact_depth (p : Purpose) (s d : Labels) (h : p.region s = some d) :
    d.length = p.level.depth := by
  cases v : p.named
  · obtain ⟨k,rfl⟩ := (here_region _ _ _ v).mp h
    simp; omega
  · obtain ⟨k,_,l,rfl⟩ := (same_parent _ _ _ v).mp h
    simp; omega
end TaxLaw.Subclauses

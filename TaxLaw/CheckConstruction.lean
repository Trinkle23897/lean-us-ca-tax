import TaxLaw.StatutoryCheck
import TaxLaw.LegalEffectOfReferences

namespace TaxLaw.CheckConstruction
open Lean StatutoryCheck ConstructionLaw

inductive Weight where
  | referenceOnly
  | prohibitInference
  | noLegalEffect
  deriving Repr, DecidableEq, ToJson

/-- §7806(a) operates on the cross-reference. Subsection (b) distinguishes
    an inference from location from the weight assigned to descriptive material. -/
def weightLaw (m : Material) (y : Outcome Weight) : Prop :=
  ((m = .seeWithinTitle ∨ m = .seeOtherLaw) ∧ y = .ordinary .referenceOnly) ∨
  ((m = .location ∨ m = .grouping) ∧ y = .ordinary .prohibitInference) ∨
  (m ∈ [.tableOfContents, .tableOfCrossReferences, .outline, .analysis, .description,
        .priorPrintSidenote, .priorPrintAncillaryTable] ∧ y = .ordinary .noLegalEffect) ∨
  ((m = .lawBeingReferenced ∨ m = .otherReference) ∧ y = .outside)

def weight (m : Material) : Outcome Weight :=
  match kind m with
  | some .seeCrossReference => .ordinary .referenceOnly
  | some .titlePlacement => .ordinary .prohibitInference
  | some .contentsOrOutline => .ordinary .noLegalEffect
  | none => .outside

theorem weight_agrees (x : Material) (y : Outcome Weight) : weight x = y ↔ weightLaw x y := by
  cases x <;> simp [weight, kind, weightLaw, eq_comm]

def construction := rule weightLaw weight weight_agrees .seeWithinTitle

/-- The exact printed text is reconstructed, including obsolete destinations.
    Nothing depends on whether the provision at the destination is in force. -/
structure Pointer where
  topic : String
  destination : String

def Pointer.text (p : Pointer) := "For " ++ p.topic ++ " see " ++ p.destination ++ "."

def Pointer.pairText (a b : Pointer) :=
  "For " ++ a.topic ++ " see " ++ a.destination ++ ", and " ++ b.topic ++ " see " ++ b.destination ++ "."

structure Citation where
  targetAsPrinted : String
  independentLegalEffect : Bool
  deriving Repr, DecidableEq, ToJson

structure ReferenceUse where
  position : Nat
  evaluatingTargetItself : Bool
  deriving Repr, FromJson, ToJson

def navigationLaw (ps : List Pointer) (x : ReferenceUse) (y : Outcome Citation) : Prop :=
  ((x.evaluatingTargetItself ∨ x.position ≥ ps.length) ∧ y = .outside) ∨
    (¬x.evaluatingTargetItself ∧ ∃ p, ps[x.position]? = some p ∧
      y = .ordinary ⟨p.destination, false⟩)

def navigate (ps : List Pointer) (x : ReferenceUse) : Outcome Citation :=
  if x.evaluatingTargetItself then .outside else
  match ps[x.position]?, independent .seeWithinTitle with
  | some p, some v => .ordinary ⟨p.destination, v⟩
  | _, _ => .outside

theorem navigation_agrees (ps : List Pointer) (x : ReferenceUse) (y : Outcome Citation) :
    navigate ps x = y ↔ navigationLaw ps x y := by
  have see : independent .seeWithinTitle = some false := rfl
  by_cases target : x.evaluatingTargetItself = true
  · simp [navigate, navigationLaw, target, eq_comm]
  by_cases has : x.position < ps.length
  · simp [navigate, navigationLaw, target, see, has, Nat.not_le.mpr has, eq_comm]
  · simp [navigate, navigationLaw, target, see, has, Nat.le_of_not_gt has, eq_comm]

def references (ps : List Pointer) :=
  rule (navigationLaw ps) (navigate ps) (navigation_agrees ps) ⟨0,false⟩

inductive Naming where
  | known | mayCite | knownAndCitable | knownAndReferred
  deriving Repr, DecidableEq, ToJson

inductive Use where
  | assignedName | permissionToCite | requiredReference
  deriving Repr, DecidableEq, ToJson, FromJson

structure Title where
  subject : String
  designation : String
  deriving Repr, DecidableEq, ToJson

/-- Ask about the express naming instruction in this section. Absence
    of express permission here does not impose a restriction elsewhere. -/
def express (m : Naming) : Use → Prop
  | .assignedName => m ≠ .mayCite
  | .permissionToCite => m = .mayCite ∨ m = .knownAndCitable
  | .requiredReference => m = .knownAndReferred

def titleLaw (m : Naming) (t : Title) (u : Use) (v : Outcome Title) : Prop :=
  (express m u ∧ v = .ordinary t) ∨ (¬express m u ∧ v = .outside)

def uses : Naming → List Use
  | .known => [.assignedName]
  | .mayCite => [.permissionToCite]
  | .knownAndCitable => [.assignedName, .permissionToCite]
  | .knownAndReferred => [.assignedName, .requiredReference]

def title (m : Naming) (t : Title) (u : Use) : Outcome Title :=
  if u ∈ uses m then .ordinary t else .outside

theorem title_agrees (m : Naming) (t : Title) (u : Use) (v : Outcome Title) :
    title m t u = v ↔ titleLaw m t u v := by
  cases m <;> cases u <;> simp [title, titleLaw, express, uses, eq_comm]

def nameOf (m : Naming) (subject designation : String) : Rule :=
  let t := Title.mk subject designation
  rule (titleLaw m t) (title m t) (title_agrees m t)
    (if m = .mayCite then .permissionToCite else .assignedName)

end TaxLaw.CheckConstruction

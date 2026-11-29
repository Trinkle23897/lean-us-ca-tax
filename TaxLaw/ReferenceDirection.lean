import TaxLaw.Evidence
namespace TaxLaw.Priority
open Lean
/-! Local effect of a statutory cross-reference. A quoted destination
    is not itself a legal determination. The matching version, affected
    subject, trigger, competing rule and scope must be established. -/
inductive Relation where
  | exceptFor | exceptOtherwise | subject | despite | disregarding
  | definedBy | meaning | described
  deriving Repr,DecidableEq,FromJson,ToJson

def Relation.word (op : Relation) (upper : Bool) : String :=
  match op with
  | .exceptFor => if upper then "Except as provided in " else "except as provided in "
  | .exceptOtherwise => if upper then "Except as otherwise provided in " else "except as otherwise provided in "
  | .subject => if upper then "Subject to " else "subject to "
  | .despite => if upper then "Notwithstanding " else "notwithstanding "
  | .disregarding => if upper then "Without regard to " else "without regard to "
  | .definedBy => if upper then "As defined in " else "as defined in "
  | .meaning => if upper then "Within the meaning of " else "within the meaning of "
  | .described => if upper then "Described in " else "described in "

inductive Issue where
  | exceptionAltersCurrentRule | constraintAllowsCurrentRule | conflictOnPoint
  | computationWithinInstruction | satisfiesCitedDescription
  deriving Repr,DecidableEq,FromJson,ToJson

def Relation.issue : Relation → Issue
  | .exceptFor | .exceptOtherwise => .exceptionAltersCurrentRule
  | .subject => .constraintAllowsCurrentRule
  | .despite => .conflictOnPoint
  | .disregarding => .computationWithinInstruction
  | .definedBy | .meaning | .described => .satisfiesCitedDescription

inductive RuleEffect where
  | noDisplacement
  | useReferencedException
  | allowUnderStatedConstraint (passes : Bool)
  | currentControlsOnConflict
  | omitReferenceForThisComputation
  | meetsCitedCriterion (result : Bool)
  deriving Repr,DecidableEq,ToJson

def apply (question : Issue) (finding : Bool) : RuleEffect :=
  match question with
  | .exceptionAltersCurrentRule => if finding then .useReferencedException else .noDisplacement
  | .conflictOnPoint => if finding then .currentControlsOnConflict else .noDisplacement
  | .constraintAllowsCurrentRule => .allowUnderStatedConstraint finding
  | .computationWithinInstruction => if finding then .omitReferenceForThisComputation else .noDisplacement
  | .satisfiesCitedDescription => .meetsCitedCriterion finding

theorem opposite_directions (i : Issue) (b : Bool) :
    (apply i b = .currentControlsOnConflict ↔ i = .conflictOnPoint ∧ b) ∧
    (apply i b = .useReferencedException ↔ i = .exceptionAltersCurrentRule ∧ b) ∧
    (apply i b = .omitReferenceForThisComputation ↔ i = .computationWithinInstruction ∧ b) := by
  cases i <;> cases b <;> simp [apply]

theorem criterion_only (i : Issue) (b t : Bool) :
    (apply i b = .meetsCitedCriterion t ↔ i = .satisfiesCitedDescription ∧ b = t) ∧
    (apply i b = .allowUnderStatedConstraint t ↔ i = .constraintAllowsCurrentRule ∧ b = t) := by
  cases i <;> cases b <;> simp [apply]
end TaxLaw.Priority

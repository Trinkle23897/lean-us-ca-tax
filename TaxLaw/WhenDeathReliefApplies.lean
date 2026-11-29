import TaxLaw.FourKindsOfNativeIncome
namespace TaxLaw.FiduciaryLaw
open Lean
open California (Date)

/-- §692(c)(2)-(3). Evidence and cause of death are findings
    of fact. A training exercise fails the military arm only. -/
inductive Target where | unitedStates | ally | participatingMultinationalForce | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Action692 where
  directedAt : Target
  terroristActivityByPreponderance : Bool
  armedForcesAndAggressionOrThreat : Bool
  trainingExercise : Bool
  deriving Repr, ToJson, FromJson

def qualifiesAction (x : Action692) :=
   x.directedAt != .other &&
     (x.terroristActivityByPreponderance || (x.armedForcesAndAggressionOrThreat && !x.trainingExercise))

inductive Death692 where
  | service (activeMemberAtDeath diedServingInZone orFromWoundDiseaseInjuryThere : Bool)
  | employed (employeeAtInjuryAndDeath diedFromActionWoundOrInjury : Bool) (action : Action692)
  | specified (causalAttackDate : Date) (woundOrInjuryFromSpecifiedAttack illnessFromAnthraxAttack
       excludedByAttorneyGeneral : Bool)
  | astronaut (inLineOfDuty : Bool)
  deriving Repr, ToJson, FromJson

def specifiedEvent (d : Date) (w i : Bool) :=
  (w && (d.stamp == 19950419 || d.stamp == 20010911)) ||
  (i && d.stamp ≥ 20010911 && d.stamp < 20020101)

def eligible692 : Death692 → Option Bool
  | .service a b c => some (a && (b || c))
  | .employed a b t => some (a && b && qualifiesAction t)
  | .specified d w i barred =>
      if d.valid then some (specifiedEvent d w i && !barred) else none
  | .astronaut l => some l

def Eligible692 : Death692 → Prop
  | .service a b c => a ∧ (b ∨ c)
  | .employed a b t => a ∧ b ∧ t.directedAt ≠ .other ∧
      (t.terroristActivityByPreponderance ∨ (t.armedForcesAndAggressionOrThreat ∧ ¬t.trainingExercise))
  | .specified d w i barred => ¬barred ∧
      ((w ∧ (d.stamp=19950419 ∨ d.stamp=20010911)) ∨
       (i ∧ 20010911≤d.stamp ∧ d.stamp<20020101))
  | .astronaut l => l

def knownDate692 : Death692 → Bool
  | .specified d .. => d.valid
  | _ => true

theorem covered_deaths (x : Death692) (v : Bool) :
   eligible692 x=some v ↔ knownDate692 x ∧ (v ↔ Eligible692 x) := by
  cases x <;> cases v <;>
    simp [eligible692,specifiedEvent,qualifiesAction,Eligible692,knownDate692] <;> grind

def ally692 (exercise : Bool) := Death692.employed true true
              ⟨.participatingMultinationalForce,false,true,exercise⟩

theorem training_limitation : eligible692 (ally692 true) = some false ∧
    eligible692 (ally692 false) = some true := by decide +kernel
end TaxLaw.FiduciaryLaw

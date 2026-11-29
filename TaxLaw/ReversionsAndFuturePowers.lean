import TaxLaw.PartiesExercisingTrustPowers
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Reversion)

/-- Values use maximum discretion in the grantor's favor. When
    a reacquisition is postponed, both valuations are for the
    period in issue, using the old and new deemed transfers. -/
structure FutureInterest where
  maximumAtOriginalInception : Reversion
  afterPostponement : Option Reversion
  deriving Repr, ToJson, FromJson

def possibleValue (v : Reversion) := v.portionAtInception>0 && v.valueAtInception ≤ v.portionAtInception
def ownsByValue (v : Reversion) :=
   100*v.valueAtInception>5*v.portionAtInception ∧
   ¬v.solelyBeforeAge21DeathLinealDescendantOwnsAllPresent

def postponed (q : FutureInterest) : Option (Bool × Bool) :=
   let first := q.maximumAtOriginalInception
   if !(possibleValue first && q.afterPostponement.all possibleValue) then none
   else some (q.afterPostponement.isSome,
     TrustIncome.reversion first && q.afterPostponement.all TrustIncome.reversion)

theorem postponement_cannot_create_inclusion (q : FutureInterest) (v : Bool × Bool) :
   postponed q=some v ↔ possibleValue q.maximumAtOriginalInception ∧
    q.afterPostponement.all possibleValue ∧ v.1=q.afterPostponement.isSome ∧
    (v.2 ↔ ownsByValue q.maximumAtOriginalInception ∧
          (∀ subsequent, q.afterPostponement=some subsequent → ownsByValue subsequent)) := by
  have value (x : Reversion) : TrustIncome.reversion x ↔ ownsByValue x := by
    have h : 20*x.valueAtInception>x.portionAtInception ↔
        100*x.valueAtInception>5*x.portionAtInception := by omega
    simp [TrustIncome.reversion,ownsByValue,←h,and_comm]
  cases v
  cases choice : q.afterPostponement <;> simp [postponed,choice,←value] <;> grind

/-- §§674(b)(2), 676(b), 677(a). The event would not itself
    yield ownership under §673 if it were a reversion. After
    the event, determine the power still held at that time. -/
structure FuturePower where
  otherwiseTriggersOwnership : Bool
  enjoymentOnlyAfterEvent : Bool
  wouldBeOwnedUnder673 : Bool
  eventOccurred : Bool
  relinquishedBeforeExercise : Bool
  deriving Repr, ToJson, FromJson

def exercisableNow (p : FuturePower) :=
  p.otherwiseTriggersOwnership && !p.relinquishedBeforeExercise &&
  !(p.enjoymentOnlyAfterEvent && !p.wouldBeOwnedUnder673 && !p.eventOccurred)

theorem adverse_timing (p : FuturePower) (v : Bool) :
    some (exercisableNow p)=some v ↔
      (v ↔ p.otherwiseTriggersOwnership ∧ ¬p.relinquishedBeforeExercise ∧
                (¬p.enjoymentOnlyAfterEvent ∨ p.wouldBeOwnedUnder673 ∨ p.eventOccurred)) := by
  cases v <;> simp [exercisableNow] <;> grind
end TaxLaw.FiduciaryLaw

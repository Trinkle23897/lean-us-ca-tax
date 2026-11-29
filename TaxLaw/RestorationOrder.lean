import TaxLaw.RestorationChoice
namespace TaxLaw.Assess
open Lean
structure Remainder where
  kind : LossClass
  origin : Nat
  remainingDollarsUnderReferencedLaw : Nat
  deriving DecidableEq,Repr,ToJson,FromJson
structure Restore where
  basis : RestorationBasis
  withDeduction : Nat
  withoutDeduction : Nat
  fromExclusion : List YearEffect
  fromCurrentNOLCarryback : List YearEffect
  unusedPriorLosses : List Remainder
  currentRemainingOperating : Nat
  allAffectedYearsAndAdjustmentsIncluded : Bool
  stateOrFTBConflictWithAppliedRegulation : Bool
  deriving Repr,ToJson,FromJson
def priorAmount (r : Restore) := (decrease r.fromExclusion).toNat
def backlog (r : Restore) := (decrease r.fromCurrentNOLCarryback).toNat
def knownAmounts (s : Bool) (r : Restore) :=
  r.fromExclusion.any (fun y => y.year < 2025) && clean s true r.fromExclusion &&
    (r.unusedPriorLosses.all fun x => x.origin > 0 && x.origin < 2025) &&
    clean s false r.fromCurrentNOLCarryback &&
    (r.fromCurrentNOLCarryback.isEmpty || r.withDeduction == 0) &&
    r.allAffectedYearsAndAdjustmentsIncluded && !(s && r.stateOrFTBConflictWithAppliedRegulation)
def useLedger (s : Bool) (r : Restore) :=
  compareClaims s r.withDeduction r.withoutDeduction (priorAmount r) (backlog r)
def afterYears (r : Restore) (credit : Bool) : List Remainder :=
  if credit then r.unusedPriorLosses
  else if r.currentRemainingOperating > 0 then [⟨.operating,2025,r.currentRemainingOperating⟩] else []
def lossLaw (s : Bool) (r : Remainder) := (r,authority s r.kind)
inductive RestorationOrder where
 | noComparisonHere (why : Barrier)
 | treatment (earlierReduction : Nat) (dollars : Balance) (futureUnder : List (Remainder × List String))
 deriving DecidableEq,Repr,ToJson
def restoreOrder (s : Bool) (r : Restore) : Option RestorationOrder :=
  let reason := originalRight s r.basis
  if reason != .eligible then some (.noComparisonHere reason)
  else if !knownAmounts s r then none
  else
    let y := useLedger s r
    some (.treatment (priorAmount r) y ((afterYears r y.choseCredit).map (lossLaw s)))
def EntitledTo (s : Bool) (r : Restore) : RestorationOrder → Prop
 | .noComparisonHere reason => ¬ RestoreCovered s r.basis ∧ originalRight s r.basis = reason
 | .treatment credit y future => RestoreCovered s r.basis ∧ knownAmounts s r ∧
    credit = priorAmount r ∧ Cheaper s r.withDeduction r.withoutDeduction credit (backlog r) y ∧
    future = (afterYears r y.choseCredit).map (lossLaw s)
theorem specified_treatment (s : Bool) (r : Restore) (p : RestorationOrder) :
   restoreOrder s r = some p ↔ EntitledTo s r p := by
  unfold restoreOrder EntitledTo
  by_cases e : originalRight s r.basis = .eligible <;> cases a : knownAmounts s r <;> cases p <;>
    simp [← may_restore,←all_components,useLedger,e] <;> grind
theorem ftb_override (r : Restore) (yes : RestoreCovered true r.basis)
    (k : r.stateOrFTBConflictWithAppliedRegulation) : restoreOrder true r = none := by
  simp [restoreOrder,(may_restore ..).2 yes,knownAmounts,k]
end TaxLaw.Assess

import TaxLaw.CheckCorporateCeilingPeriods

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CreditCeiling
open ConstructionLaw (CapClass)

def available (x : Credit) := min (ownerCents x.entitlement) x.creditCapacityIgnoringThisLimitCents

structure Effect where
  owner : Nat
  provision : String
  role : CapClass
  passedThisLimitCents : Nat
  deniedForOtherReasonsCents : Nat
  deniedOnlyByThisLimitCents : Nat
  ordinaryCarryOr3870Cents : Nat
  filmRefundDeferredTo2027Cents : Nat
  extraCarryPeriodsForSameCredit : Nat
  remainingCapCents : Nat
  deriving Repr, ToJson, DecidableEq

/-- "Passed" is not an income tax credit for a §6902.5 amount.
    It measures how much this income-tax limit leaves to that statute. -/
def atTurn (p : Period) (co : Bool) (room : Nat) (x : Credit) : Effect :=
  let cls := treatment p co x
  let allowed := if cls == .chargeable then min room (available x) else available x
  let denied := available x - allowed
  let film := if x.use == .program4Annual then denied else 0
  let extension := (x.priorDenialsForSameLotUnderThisSection.filter (· > 0)).length +
    if denied > 0 then 1 else 0
  let left := if cls == .chargeable || p == .half then room-allowed else room
  ⟨x.ownerIndex,identity x,cls, allowed,ownerCents x.entitlement - available x,denied,
    denied-film,film,extension,left⟩

def Applied (p : Period) (co : Bool) (room : Nat) (x : Credit) (v : Effect) :=
  v.owner = x.ownerIndex ∧ v.provision = identity x ∧ Role p co x v.role ∧
  v.deniedForOtherReasonsCents = ownerCents x.entitlement - x.creditCapacityIgnoringThisLimitCents ∧
  v.deniedOnlyByThisLimitCents + v.passedThisLimitCents + v.deniedForOtherReasonsCents = ownerCents x.entitlement ∧
  (v.role = .chargeable → v.passedThisLimitCents ≤ room) ∧
  (v.deniedOnlyByThisLimitCents > 0 → v.role = .chargeable ∧ v.passedThisLimitCents = room) ∧
  v.ordinaryCarryOr3870Cents + v.filmRefundDeferredTo2027Cents = v.deniedOnlyByThisLimitCents ∧
  (x.use = .program4Annual → v.ordinaryCarryOr3870Cents = 0) ∧
  (x.use ≠ .program4Annual → v.filmRefundDeferredTo2027Cents = 0) ∧
  v.extraCarryPeriodsForSameCredit =
    ((v.deniedOnlyByThisLimitCents :: x.priorDenialsForSameLotUnderThisSection).filter (· > 0)).length ∧
  (if p = .half ∨ v.role = .chargeable then v.remainingCapCents = room-v.passedThisLimitCents
   else v.remainingCapCents = room)

theorem reason_and_extension (p : Period) (co : Bool) (room : Nat) (x : Credit) (v : Effect) :
    atTurn p co room x = v ↔ Applied p co room x v := by
  have count (ds : List Nat) (n : Nat) :
      ((n :: ds).filter (· > 0)).length = (ds.filter (· > 0)).length + (if n > 0 then 1 else 0) := by
    by_cases h : n > 0 <;> simp [h]
  have d : ownerCents x.entitlement - x.creditCapacityIgnoringThisLimitCents =
      ownerCents x.entitlement - available x := by unfold available; omega
  have k : available x ≤ ownerCents x.entitlement := Nat.min_le_left _ _
  simp only [Applied,←which_credits,count,d]
  constructor
  · intro h
    subst v
    by_cases g : treatment p co x = .chargeable <;> by_cases f : x.use = .program4Annual <;>
      simp [atTurn,g,f] <;> grind
  · rintro ⟨owner,name,cls,other,sum,limited,full,carry,film,ordinary,extension,used⟩
    have amount : v.passedThisLimitCents =
        (if treatment p co x == .chargeable then min room (available x) else available x) := by
      split <;> grind
    have difference : available x - v.passedThisLimitCents = v.deniedOnlyByThisLimitCents := by omega
    unfold atTurn
    dsimp only
    rw [←amount,difference]
    cases v
    simp only [Effect.mk.injEq]
    grind

def applyAll (p : Period) (co : Bool) (room : Nat) : List Credit → List Effect
  | [] => []
  | x :: rest =>
    let v := atTurn p co room x
    v :: applyAll p co v.remainingCapCents rest

def AllMembers (p : Period) (co : Bool) (room : Nat) : List Credit → List Effect → Prop
  | [], [] => True
  | x :: xs, v :: vs => Applied p co room x v ∧ AllMembers p co v.remainingCapCents xs vs
  | _, _ => False

theorem group_reduction (p : Period) (co : Bool) (room : Nat) (xs : List Credit) (vs : List Effect) :
    applyAll p co room xs = vs ↔ AllMembers p co room xs vs := by
  induction xs generalizing room vs with
  | nil => cases vs <;> simp [applyAll,AllMembers]
  | cons x xs ih =>
    cases vs <;> simp [applyAll,AllMembers,←reason_and_extension,←ih]
    grind

def debited (v : Effect) := if v.role == .chargeable then v.passedThisLimitCents else 0
def eligible (p : Period) (co : Bool) (x : Credit) :=
  if treatment p co x == .chargeable then available x else 0

theorem one_shared_limit (p : Period) (co : Bool) (room : Nat) (xs : List Credit) (h : p ≠ .half) :
    ((applyAll p co room xs).map debited).sum = min room (xs.map (eligible p co)).sum := by
  induction xs generalizing room with
  | nil => simp [applyAll]
  | cons x rest ih =>
    simp only [applyAll, List.map_cons,List.sum_cons,ih]
    by_cases g : treatment p co x = .chargeable <;> simp [atTurn,debited,eligible,g,h]
    omega

end CreditCeiling
end TaxLaw.CheckCorporate

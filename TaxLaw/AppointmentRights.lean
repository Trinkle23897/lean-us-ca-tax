import TaxLaw.SharedEstate
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

-- Allocate any joint fractional interest before applying the
-- annual lapse exception. Joint holders are counted incl. the possessor.
structure Power where
  oldOct1942OrQualifyingWill : Bool
  exercisableForSelfEstateOrCreditors : Bool
  limitedToAscertainableHEMS : Bool
  jointOnly : Bool
  creatorOrSubstantialAdverseConsent : Bool
  permittedJointBeneficiaryCount : Nat
  protectedOldPartialRelease : Bool
  deriving Repr, ToJson, FromJson
def generalPower (p : Power) :=
  p.exercisableForSelfEstateOrCreditors && !p.limitedToAscertainableHEMS &&
   !(p.jointOnly && (p.oldOct1942OrQualifyingWill || p.creatorOrSubstantialAdverseConsent)) &&
   !(p.oldOct1942OrQualifyingWill && p.protectedOldPartialRelease)
def affected (p : Power) (fmv : Nat) :=
  if generalPower p then DRD.ratio 1 (if p.jointOnly then max 1 p.permittedJointBeneficiaryCount else 1) fmv else 0
def protectedLapse (assets : Nat) := max 5000 (DRD.ratio 1 20 assets)
inductive Act where
  | held | exercisedByWill | exercisedLiving | released | lapsed (assetsForYear : Nat)
  deriving Repr, ToJson, FromJson
structure Appointment where
  authority : Power
  act : Act
  fmvAtAct : Nat
  fmvAtDeath : Nat
  heldExerciseOrReleaseEquivalent2035to2038 : Bool
  newPostponingPower : Bool
  livingExerciseEquivalent2035to2037 : Bool
  deriving Repr, ToJson, FromJson
def giftPower (a : Appointment) :=
  let z := affected a.authority a.fmvAtAct
  let old := a.authority.oldOct1942OrQualifyingWill
  match a.act with
  | .held | .exercisedByWill => 0
  | .exercisedLiving => if !old && a.newPostponingPower then a.fmvAtAct else z
  | .released => if old then 0 else z
  | .lapsed assets => if old then 0 else z-protectedLapse assets
def estatePower (a : Appointment) :=
  let z := affected a.authority a.fmvAtDeath
  let old := a.authority.oldOct1942OrQualifyingWill
  let transfer := a.heldExerciseOrReleaseEquivalent2035to2038
  let defer := !old && a.newPostponingPower
  match a.act with
  | .held => if old then 0 else z
  | .exercisedByWill => if defer then a.fmvAtDeath else z
  | .exercisedLiving =>
      if defer && a.livingExerciseEquivalent2035to2037 then a.fmvAtDeath
      else if transfer then z else 0
  | .released => if !old && transfer then z else 0
  | .lapsed _ => if !old && transfer then DRD.ratio (giftPower a) a.fmvAtAct a.fmvAtDeath else 0
def atExercise : Article "US:2514" := ⟨direct (fun _ => true) giftPower⟩
def deathPower : Article "US:2041" := ⟨direct (fun _ => true) estatePower⟩
theorem annual_lapse (p : Appointment) (value : Nat)
    (h : affected p.authority p.fmvAtAct ≤ 5000) :
    giftPower {p with act := .lapsed value} = 0 := by
  simp only [giftPower,protectedLapse]; split <;> omega

structure Refusal where
  created : Date
  turned21 : Date
  delivered : Date
  toSpecifiedRecipient : Bool
  alreadyAcceptedAnything : Bool
  writtenNoQualificationIrrevocable : Bool
  undividedOrEntire : Bool
  passesUndirectedToSpouseOrOther : Bool
  equivalentFullWrittenTransferToDefaultTaker : Bool
  deriving Repr, ToJson, FromJson
def lastRefusal (d : Refusal) :=
  later (if d.created.stamp < d.turned21.stamp then d.turned21 else d.created) 9
def qualifiedRefusal (d : Refusal) :=
  d.created.valid && d.turned21.valid && d.delivered.valid && d.created.stamp ≤ d.delivered.stamp &&
   d.delivered.stamp ≤ (lastRefusal d).stamp &&
   d.toSpecifiedRecipient && !d.alreadyAcceptedAnything &&
   ((d.writtenNoQualificationIrrevocable && d.undividedOrEntire && d.passesUndirectedToSpouseOrOther) ||
     d.equivalentFullWrittenTransferToDefaultTaker)
def neverReceived (q : Refusal × Nat) :=
  if qualifiedRefusal q.1 then 0 else q.2
def disclaimer : Article "US:2518" :=
  ⟨checked (fun _ : Refusal × Nat => true) (fun t => qualifiedRefusal t.1) Prod.snd
      (fun _ => 0) neverReceived (fun _ _ => rfl)⟩
def disclaimerApplies : Article "US:2046" := ⟨disclaimer.rule⟩
theorem acceptance_bars_refusal (p : Refusal) (n : Nat) (h : p.alreadyAcceptedAnything) :
    neverReceived (p,n) = n ∧ disclaimerApplies.rule = disclaimer.rule := by
  simp [neverReceived,qualifiedRefusal,h,disclaimerApplies]
end TaxLaw.Succession

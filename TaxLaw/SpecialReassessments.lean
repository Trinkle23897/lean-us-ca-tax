import TaxLaw.RepairAndPay
import TaxLaw.AppraisalWindow
namespace TaxLaw.DamageLaw
open Lean
open Parcel
structure Canyon where
 decisionStamp : Nat
 distanceFeetFromCenterOfChiquitaCanyon : Nat
 fullCashDeclineDueToSubsurfaceHeatEvent : Nat
 correspondingAssessedDecline : Nat
 alreadyPaidHigher : Bool
 deriving Repr,FromJson,ToJson
-- The assessor must reassess even where no decline is found.
-- Report the effective lien date, change to full cash value,
-- amount to notify, and additional notice of right to claim refund.
def radius (x : Canyon) : Option (Nat × Nat × Nat × Bool) :=
 if x.decisionStamp<20251001 || x.distanceFeetFromCenterOfChiquitaCanyon>26400 then none
 else some (20220101,x.fullCashDeclineDueToSubsurfaceHeatEvent,x.correspondingAssessedDecline,x.alreadyPaidHigher)
theorem retroactive_assessment (x : Canyon) (v : Option (Nat × Nat × Nat × Bool)) :
 some (radius x)=some v ↔
 if x.distanceFeetFromCenterOfChiquitaCanyon≤5280*5 ∧ 20251001≤x.decisionStamp
 then v=some (20220101,x.fullCashDeclineDueToSubsurfaceHeatEvent,x.correspondingAssessedDecline,x.alreadyPaidHigher)
 else v=none := by simp [radius];grind
def jan2025 (x : Wildfire) := (january x).toOption
theorem instead_of_general_rule (x : Wildfire) (v : WildReport) :
 jan2025 x=some v ↔ x.assessedOn.valid ∧ x.assessedOn.stamp≥20251010 ∧
 x.eligible170=some v.useRegular170Process ∧
 (v.dateOfDamageAsJanuary1 ↔ x.governorAndRealPropertyImpactedBy2025Fire ∧
     Calamity.yearOf x.fire=some 2025 ∧ x.lossIncludingPersonaltyDollars≥10000 ∧ ¬v.useRegular170Process) ∧
 v.taxableBeforeOtherExemptionsHere=(if v.useRegular170Process then none else
     some (min x.factoredBaseJanuary1 (if v.dateOfDamageAsJanuary1 then
       x.dayOfLossRealPropertyOnlyFMV else x.lienDateOrdinaryFMV))) := by
 cases v;cases k:x.eligible170 <;>
   simp [jan2025,january,Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
         Except.toOption,k,fallback,fallbackValue] <;>grind
structure Disturbance where
 before1994 : Bool
 delinquent92to93Residential : Bool
 clearClose91to92 : Bool
 hardshipFromLAUnrestEstablished : Bool
 eligibleHomeowner : Bool
 declarationUnderPenalty : Bool
 businessWorkOrQualifiedResidenceInZone : Bool
 ownerFiledAsPrescribed : Bool
 previouslyPaidInterestAndPenalty : Nat
 deriving ToJson,FromJson,Repr
-- Relief, whether to cease collection/penalties now,
-- and pre-claim interest/penalties eligible for a refund claim.
def hardship (x : Disturbance) :=
 let a:=x.ownerFiledAsPrescribed && x.delinquent92to93Residential && x.clearClose91to92 && x.eligibleHomeowner &&
   (x.hardshipFromLAUnrestEstablished || (x.declarationUnderPenalty && x.businessWorkOrQualifiedResidenceInZone))
 (a,a && x.before1994,if a then x.previouslyPaidInterestAndPenalty else 0)
theorem loss_in_zone (x : Disturbance) (v : Bool × Bool × Nat) :
 some (hardship x)=some v ↔
 (v.1 ↔ x.delinquent92to93Residential ∧ x.eligibleHomeowner ∧ x.clearClose91to92 ∧ x.ownerFiledAsPrescribed ∧
   (¬x.hardshipFromLAUnrestEstablished→x.businessWorkOrQualifiedResidenceInZone ∧ x.declarationUnderPenalty)) ∧
 (v.2.1 ↔ x.before1994 ∧ v.1) ∧
 v.2.2=(if v.1 then x.previouslyPaidInterestAndPenalty else 0) := by
 rcases v with ⟨a,b,c⟩;simp [hardship];grind
end TaxLaw.DamageLaw

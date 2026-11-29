import TaxLaw.ParcelAdministration
namespace TaxLaw.RealLaw
open Lean
open California (Date)
open ParcelClaims (Defect)
deriving instance Repr,ToJson,FromJson for Defect
-- These are nominal periods after an assessor makes the indicated
-- findings. An outside deadline does not certify the actual grant.
def possibleNotice (x : Defect) :=
  x.original.valid && x.notified.valid &&
    (x.noReasonableNoticeBeforeSixMonths || x.notified.stamp ≤ (Procedure.months x.original 6).stamp)
def additionalTime (x : Defect) : Option (Option (Authority × Date)) :=
  if !possibleNotice x then none
  else some ((ParcelClaims.extensionCeiling x).map fun d =>
     (if x.noReasonableNoticeBeforeSixMonths then .required else .discretionary,d))
def specialDeadline (x : Defect) (a : Option (Authority × Date)) :=
  let openClaim := x.timelyButMissingSignatureOrInformation ∧ x.reasonableGoodCauseFound ∧
                                   ¬x.alreadyExtendedThisPeriod
  (¬openClaim ∧ a = none) ∨
  (openClaim ∧ x.noReasonableNoticeBeforeSixMonths ∧ a = some (.required,Procedure.months x.notified 3)) ∨
  (openClaim ∧ ¬x.noReasonableNoticeBeforeSixMonths ∧ a = some (.discretionary,Procedure.months x.original 6))
theorem defective_affidavit (x : Defect) (a : Option (Authority × Date)) :
    additionalTime x = some a ↔ possibleNotice x ∧ specialDeadline x a := by
  unfold additionalTime ParcelClaims.extensionCeiling specialDeadline
  dsimp only
  split <;> (try split) <;> (try split) <;> simp_all <;> grind
def incomplete (delay : Bool) : Defect :=
  ⟨true,true,false,delay,⟨2025,if delay then 9 else 5,1⟩,⟨2025,2,18⟩⟩
structure FallBack where
  timelyVeteranFirstOrPriorYearRejected : Bool
  principalOtherwiseQualified : Bool
  churchOrReligiousRejected : Bool
  requestDate : Option Date
  followingLien : Date
  deriving Repr,ToJson,FromJson
def secondTry (veteran : Bool) (x : FallBack) : Option (Option Date) :=
  if !x.followingLien.valid || !x.requestDate.all Date.valid then none
  else if veteran then some (ParcelClaims.lastAlternative x.timelyVeteranFirstOrPriorYearRejected true
                                 x.principalOtherwiseQualified x.requestDate x.followingLien)
  else if x.churchOrReligiousRejected then
    x.requestDate.map fun d => some (California.Statute.plusDays 15 d) else some none
def timeToFile (veteran : Bool) (x : FallBack) (a : Option Date) : Prop :=
  let eligible := if veteran then x.timelyVeteranFirstOrPriorYearRejected ∧ x.principalOtherwiseQualified
                              else x.churchOrReligiousRejected = true
  (¬eligible ∧ a = none) ∨
  (eligible ∧ ((∃ d, x.requestDate = some d ∧ a = some (California.Statute.plusDays 15 d)) ∨
               (veteran ∧ x.requestDate = none ∧ a = some x.followingLien)))
theorem filing_another_claim (old : Bool) (x : FallBack) (d : Option Date) :
    secondTry old x = some d ↔
    x.followingLien.valid ∧ x.requestDate.all Date.valid ∧ timeToFile old x d := by
  cases old <;> cases g : x.requestDate <;>
    simp [secondTry,ParcelClaims.lastAlternative,timeToFile,g] <;> grind
def substituteClaim (notified : Bool) : FallBack :=
  ⟨true,true,false,if notified then some ⟨2025,8,11⟩ else none,⟨2026,1,1⟩⟩
structure LateSecond where
  allowedPartialAfterNov15 : Bool
  countyAppliedToSecond : Bool
  bothPaidByDec10 : Bool
  appliedForRefund : Bool
  amountSaved : Nat
  secondOwed : Nat
  deriving Repr,ToJson,FromJson
-- Permission to apply to installment two and duty to refund on a claim.
-- Use the December delinquency rule separately for installment one.
def partialSecond (x : LateSecond) : Option (Bool × Bool) :=
  if x.countyAppliedToSecond && !x.allowedPartialAfterNov15 then none
  else some (x.allowedPartialAfterNov15,ParcelClaims.refundRequired x.countyAppliedToSecond
               x.bothPaidByDec10 x.appliedForRefund x.amountSaved x.secondOwed)
theorem partial_and_refund (x : LateSecond) (p : Bool × Bool) :
    partialSecond x = some p ↔ p.1 = x.allowedPartialAfterNov15 ∧ (x.countyAppliedToSecond → p.1) ∧
        (p.2 = true ↔ x.countyAppliedToSecond ∧ x.appliedForRefund ∧
                     (x.bothPaidByDec10 ∨ x.secondOwed < x.amountSaved)) := by
  cases p
  unfold partialSecond ParcelClaims.refundRequired
  split <;> simp_all <;> grind
end TaxLaw.RealLaw

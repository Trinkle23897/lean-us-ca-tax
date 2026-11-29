import TaxLaw.AlternativeFiling
namespace TaxLaw.RealLaw
open Lean
open California (Date)
open ParcelClaims (VeteranClaim Cancellation)
-- The claim date and threshold dates include all granted extensions.
-- A valid full award and the amount already timely allowed are distinct.
def cancelPct (q : VeteranClaim) := (ParcelClaims.cancellation q).toOption
theorem allowed_refund (q : VeteranClaim) (v : Cancellation) :
    cancelPct q = some v ↔ q.filed.valid ∧ q.qualificationAndUnextendedClockVerified ∧
    q.cancellationOrRefundPeriodOpen ∧ q.alreadyTimelyBasicCents ≤ q.fullEligibleCents ∧
    ParcelClaims.clock q = some (v.fullClaimBy,v.rateOnRemainder) ∧
    v.furtherTimes100Cents = v.rateOnRemainder*(q.fullEligibleCents-q.alreadyTimelyBasicCents) ∧
    v.totalTimes100Cents = 100*q.alreadyTimelyBasicCents+v.furtherTimes100Cents := by
  cases v
  unfold cancelPct ParcelClaims.cancellation
  cases ParcelClaims.clock q with
  | none => dsimp only;split <;> simp [Bind.bind,Except.bind,throw,throwThe,Except.toOption]
  | some a =>
    obtain ⟨due,p⟩ := a
    dsimp only
    split
    · simp [Bind.bind,Except.bind,throw,throwThe,Except.toOption];grind
    · simp only [Pure.pure,Except.pure,Except.toOption,Option.some.injEq,Cancellation.mk.injEq,
         ParcelClaims.benefit100,Prod.mk.injEq]
      grind
structure EntitlementDate where
  effectiveFrom : Date
  receivedRating : Option Date
  deriving Repr,ToJson,FromJson
def clockFrom (rating : Bool) (q : EntitlementDate) : Option Date :=
   if !q.effectiveFrom.valid || q.receivedRating.isSome != rating then none
   else if rating then q.receivedRating.filter (fun d => d.valid2025 && q.effectiveFrom.stamp ≤ d.stamp)
   else if q.effectiveFrom.valid2025 && q.effectiveFrom.stamp > 20250101 then some q.effectiveFrom else none
def windowFrom (rating : Bool) (q : EntitlementDate) :=
  (clockFrom rating q).map fun d => (q.effectiveFrom,ParcelClaims.initialDeadline d)
theorem later_period (rating : Bool) (q : EntitlementDate) (s : Date × Date) :
    windowFrom rating q = some s ↔ ∃ e, clockFrom rating q = some e ∧ s.1 = q.effectiveFrom ∧
      (let a := California.Statute.plusDays 90 e
       let b := ParcelClaims.followingLien e
       (b.stamp ≤ a.stamp ∧ s.2 = a) ∨ (a.stamp < b.stamp ∧ s.2 = b)) := by
  unfold windowFrom ParcelClaims.initialDeadline ParcelClaims.later
  cases s;cases clockFrom rating q <;> simp;grind
def entitled (rating : Bool) : EntitlementDate :=
  ⟨⟨2025,3,1⟩,if rating then some ⟨2025,12,3⟩ else none⟩
structure EndOfClaim where
  day : Date
  transferToIneligible : Bool
  ceasedPrincipalUseAfterExceptions : Bool
  deriving Repr,ToJson,FromJson
def redetermine (q : EndOfClaim) : Option (Option Date) :=
  if !q.day.valid then none else some
    (if q.transferToIneligible || q.ceasedPrincipalUseAfterExceptions then some q.day else none)
theorem end_and_assess (q : EndOfClaim) (date : Option Date) :
   redetermine q = some date ↔ q.day.valid ∧
     ((date = some q.day ∧ (q.transferToIneligible ∨ q.ceasedPrincipalUseAfterExceptions)) ∨
      (date = none ∧ ¬q.transferToIneligible ∧ ¬q.ceasedPrincipalUseAfterExceptions)) := by
  unfold redetermine;grind
end TaxLaw.RealLaw

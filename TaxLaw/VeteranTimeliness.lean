import TaxLaw.HouseClaimTime
namespace TaxLaw.ParcelClaims
open SourceReading Procedure Merchants Lean
inductive Occasion where
 | annual (adjustedFebruaryDeadline adjustedDecemberDeadline : Date) (byFive : Bool)
 | newEligibility (since : Date) (delayedRatingReceived : Option Date)
 deriving Repr,ToJson,FromJson
def followingLien (d : Date) : Date := ⟨d.year+1,1,1⟩
def later (a b : Date) := if a.stamp ≥ b.stamp then a else b
def initialDeadline (event : Date) :=
 later (California.Statute.plusDays 90 event) (followingLien event)
theorem given_both_periods (d : Date) : (followingLien d).stamp ≤ (initialDeadline d).stamp ∧
 (California.Statute.plusDays 90 d).stamp ≤ (initialDeadline d).stamp := by
 unfold initialDeadline later; split <;> omega
def firstPurchase (purchased occupied : Date) :=
 if occupied.stamp ≤ (California.Statute.plusDays 90 purchased).stamp then purchased else occupied

/-- Values as of the claim, after any required proration. For a §276(b)
    higher-tier annual claim preserve the relief already timely obtained.
    Amounts include all eligible tax, interest and penalties. -/
structure VeteranClaim where
  reason : Occasion
  filed : Date
  qualificationAndUnextendedClockVerified : Bool
  cancellationOrRefundPeriodOpen : Bool
  fullEligibleCents : Nat
  alreadyTimelyBasicCents : Nat
  deriving Repr,ToJson,FromJson
def annualPercent (d full last : Date) (byFive : Bool) :=
 if d.stamp < full.stamp || (d == full && byFive) then 100
 else if d.stamp ≤ last.stamp then 90 else 85
def clock (q : VeteranClaim) : Option (Date × Nat) :=
 match q.reason with
 | .annual full last limit =>
   if !full.valid2025 || full.stamp<20250215 || !last.valid || last.stamp<20251210 ||
      full.stamp > last.stamp || q.filed.stamp<20250101 then none
   else some (full,annualPercent q.filed full last limit)
 | .newEligibility since received =>
   let event := received.getD since
   if !since.valid || since.stamp>event.stamp || !event.valid2025 ||
      event.stamp>q.filed.stamp || q.alreadyTimelyBasicCents>0 then none
   else let last := initialDeadline event
        some (last,if q.filed.stamp≤last.stamp then 100 else 85)
def benefit100 (full timely pct : Nat) := timely*100 + (full-timely)*pct
theorem upgrade_protection (full timely pct : Nat) (h : timely≤full) (maxRate : pct≤100) :
 timely*100 ≤ benefit100 full timely pct ∧ benefit100 full timely pct ≤ full*100 := by
 have b := Nat.mul_le_mul_left (full-timely) maxRate
 unfold benefit100; omega
structure Cancellation where
  fullClaimBy : Date
  rateOnRemainder : Nat
  totalTimes100Cents : Nat
  furtherTimes100Cents : Nat
  deriving Repr,DecidableEq,ToJson
def cancellation (q : VeteranClaim) : Except String Cancellation := do
 if !q.filed.valid || !q.qualificationAndUnextendedClockVerified || !q.cancellationOrRefundPeriodOpen ||
      q.alreadyTimelyBasicCents>q.fullEligibleCents then
    throw "Confirm independent entitlement, effective date, deemed filing, proration and refunds period."
 let some (due,p) := clock q | throw "Check rating receipt, claim type, dates and annual exemption amount."
 let t := benefit100 q.fullEligibleCents q.alreadyTimelyBasicCents p
 return ⟨due,p,t,t-100*q.alreadyTimelyBasicCents⟩
def delayedClaim (d : Nat) : VeteranClaim :=
 ⟨.newEligibility ⟨2025,2,15⟩ (some ⟨2025,12,3⟩),⟨2026,3,d⟩,true,true,140000,0⟩
def upgradeClaim (d : Nat) : VeteranClaim :=
 ⟨.annual ⟨2025,2,18⟩ ⟨2025,12,10⟩ true,⟨2025,12,d⟩,true,true,262950,175298⟩
def errorCosts (q : Bool × Bool × Bool × Bool) :=
 let (incorrectlyAllowed,assessorError,claimantKnowinglyWrong,omittedTimelyNotice) := q
 (incorrectlyAllowed,incorrectlyAllowed && !assessorError,
    incorrectlyAllowed && (claimantKnowinglyWrong || omittedTimelyNotice))
def representative : Article "CA:252" :=
  ⟨ifInScope "When guardian, conservator or power of attorney files, declaration of sufficient financial knowledge is required."⟩
def nonlocal : Article "CA:252.1" :=
  ⟨ifInScope "In a different county from residence, file the veteran affidavit in duplicate. Send duplicate to county of residence."⟩
def otherOath : Article "CA:253" :=
  ⟨onFacts (fun x : Bool × Bool × Bool =>
   let (establishedQualifyingCause,unableToAttend,deputyUnavailable) := x
   establishedQualifyingCause && unableToAttend && deputyUnavailable)⟩
def overseas : Article "CA:273" :=
  ⟨direct (fun periodAndFailureDueToOverseasService : Bool => periodAndFailureDueToOverseasService)
   (fun _ => "§255 time limit waived. Current specified fiscal-year tax, penalty and interest on qualifying $1000 canceled or refunded.")⟩
def ordinaryLate : Article "CA:273.5" :=
  ⟨onFacts (fun fullValueCents : Nat => min 320000 (California.ppm fullValueCents 800000))⟩
def annualRate : Article "CA:276" :=
  ⟨onFacts cancellation⟩
def clockRating : Article "CA:276.1" :=
  ⟨onFacts (fun received : Date => initialDeadline received)⟩
def clockOther : Article "CA:276.2" :=
  ⟨onFacts (fun eligibleAfterLien : Date => initialDeadline eligibleAfterLien)⟩
def cease : Article "CA:276.3" :=
  ⟨direct (fun x : Bool × Bool × Date => x.1 || x.2.1)
   (fun (_transferredToIneligible,_principalUseEndedAfterExceptions,date) => (date,"Terminate and apply §531.1."))⟩
def deceased : Article "CA:277" :=
  ⟨onFacts (fun q : Bool × Bool =>
   let (authorizedEstateRepresentative,deceasedTrustAssetTrustee) := q
   authorizedEstateRepresentative || deceasedTrustAssetTrustee)⟩
def sendReminder : Article "CA:278" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (priorClaimant,transferredSincePriorLien) := q
    priorClaimant && !transferredSincePriorLien)⟩
def purchaseDate : Article "CA:279" :=
  ⟨direct (fun p : Date × Date => p.1.valid && p.2.valid && p.1.stamp≤p.2.stamp)
   (fun p => firstPurchase p.1 p.2)⟩
def erroneous : Article "CA:279.5" :=
  ⟨onFacts errorCosts⟩
end TaxLaw.ParcelClaims

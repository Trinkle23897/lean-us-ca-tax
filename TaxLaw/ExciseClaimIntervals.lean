import TaxLaw.ReadingEveryParagraph
import TaxLaw.RefundClockCalendar
import California.Nominal

/-! Parallel procedures in separate California revenue laws. Every caller
    fixes one source and its statutory references. Calendar deadlines are
    nominal, before special extensions, service rules or court holidays. -/
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (TollTest paused History Days Incapacity qualifying)
open California (Date)

inductive Effect where
  | instruction (rule : String)
  | deadline (nominal : Date)
  | cents (amount : Nat)
  | days (number : Nat)
  -- Exact rate in basis points. Divide the first number by the second.
  | rate (basisPoints denominator : Nat)
  | review (question : String)
  deriving Repr, DecidableEq, ToJson

inductive PaymentChannel where
  | voluntary | levy | lien | otherEnforcement
  deriving Repr, DecidableEq, ToJson, FromJson

structure ForcedClaim where
  channel : PaymentChannel
  overpaid : Date
  claimed : Option Date
  principalCents : Nat
  penaltyCents : Nat
  interestCents : Nat
  deriving Repr, ToJson, FromJson

def enforcedAmount (x : ForcedClaim) :=
  x.principalCents + x.penaltyCents + x.interestCents
def enforcementDates (x : ForcedClaim) :=
  x.overpaid.valid && x.claimed.all (fun d => d.valid && x.overpaid.stamp ≤ d.stamp)
def timelyEnforcedClaim (x : ForcedClaim) :=
  enforcementDates x && x.channel != .voluntary && enforcedAmount x > 0 &&
    x.claimed.any (Procedure.withinMonths x.overpaid 36)

def enforcedRows (src ref : String) (x : ForcedClaim) : Plan Effect :=
  ⟨src,[[
    clause (¬enforcementDates x) False (.review "Verify the overpayment and claim dates."),
    clause (enforcementDates x ∧ x.channel ≠ .voluntary ∧ enforcedAmount x > 0)
      False (.deadline (Procedure.months x.overpaid 36)),
    clause (timelyEnforcedClaim x) False (.instruction ("Approve the refund notwithstanding §" ++ ref ++ ".")),
    clause (timelyEnforcedClaim x) False (.cents (enforcedAmount x))]]⟩

def collectedInterestAlone (day : Nat) : ForcedClaim :=
  ⟨.lien,⟨2022,7,21⟩,some ⟨2025,7,day⟩,0,0,201⟩
theorem interest_only_deadline :
    timelyEnforcedClaim (collectedInterestAlone 21) ∧
    timelyEnforcedClaim (collectedInterestAlone 22) = false := by decide +kernel
theorem voluntary_excluded_from_special_route (x : ForcedClaim) :
    timelyEnforcedClaim {x with channel := .voluntary} = false := by
  simp [timelyEnforcedClaim]

structure VoluntaryDelay where
  amountOverpaidCents : Nat
  foundIntentional : Bool
  foundCareless : Bool
  claimFiled : Bool
  /-- First requested day through the day preceding afterLast. -/
  requestedDeferral : Option Days
  deriving Repr, ToJson, FromJson

def denial (v : VoluntaryDelay) :=
  v.amountOverpaidCents > 0 && (v.foundIntentional || v.foundCareless)
def deferralDays (v : VoluntaryDelay) :=
  let w := v.requestedDeferral.getD ⟨0,0⟩
  if v.claimFiled then w.afterLast-w.first else 0
def delayRows (src : String) (v : VoluntaryDelay) : Plan Effect :=
  ⟨src,[
   [clause (denial v) False (.instruction "Deny interest on this overpayment.")],
   [clause (deferralDays v > 0) False
      (.instruction "May condition deferral on waiver of interest only for the requested period."),
    clause (deferralDays v > 0) False (.days (deferralDays v)),
    clause (v.requestedDeferral.any (fun w => w.afterLast < w.first)) False
      (.review "Verify the requested period.")]]⟩

theorem deferral_alone_does_not_deny_interest (v : VoluntaryDelay)
    (hi : v.foundIntentional = false) (hc : v.foundCareless = false) :
    denial v = false := by simp [denial,hi,hc]

-- §55222.1 prints "ran be expected." Compare the actual-duration and
-- expected-duration readings. A terminal impairment qualifies under both.
def actualDurationOnly (h : History) : History :=
  {h with unable := h.unable.map fun i => {i with expectedContinuousMonths := 0}}
def tollDays (x : TollTest) :=
  (paused .californiaSales x.history x.elapsed).length
def expectedMatters (x : TollTest) :=
  tollDays x != tollDays {x with history := actualDurationOnly x.history}
def disabilityDays (src ref : String) (x : TollTest) : Option Nat :=
  if x.provision != ref || !x.history.usable || x.elapsed.afterLast < x.elapsed.first ||
    (src == "55222.1" && expectedMatters x) then none
  else some (tollDays x)

theorem tolled_once_per_day (src ref : String) (x : TollTest) (n : Nat)
    (h : disabilityDays src ref x = some n) :
    n ≤ x.elapsed.afterLast-x.elapsed.first ∧
    (paused .californiaSales x.history x.elapsed).Nodup := by
  unfold disabilityDays at h
  split at h
  · cases h
  · cases h
    exact (ReturnsAndCollectionLaw.days_unique ..).symm

theorem representative_blocks_day (x : TollTest) (d : Nat)
    (hs : ∃ a ∈ x.history.spouseOrOtherAuthority, a.contains d) :
    d ∉ paused .californiaSales x.history x.elapsed := by
  rw [ReturnsAndCollectionLaw.day_iff]
  grind

def disabilityRows (src ref : String) (x : TollTest) : Plan Effect :=
  let stop := disabilityDays src ref x
  let applies := stop.isSome && x.history.coveredIndividual
  let bar := x.history.alreadyBarredWhenActTookEffect
  ⟨src,[
   [clause applies bar (.days (stop.getD 0)),
    clause stop.isNone False (.review ("Verify the §" ++ ref ++ " clock, dates, and any disputed disability language."))],
   [clause (applies ∧ x.history.unable.any (qualifying .californiaSales)) bar
       (.instruction "Count periods of medically proven inability during life under the terminal or continuous-duration test.")],
   [clause (applies ∧ ¬x.history.spouseOrOtherAuthority.isEmpty) False
       (.instruction "Exclude days of financial authority held by a spouse or other person.")],
   [clause applies bar (.instruction "No restriction on the date the disability began."),
    clause (applies ∧ bar) False (.instruction "Do not revive a previously barred refund claim.")]]⟩

def interruptedPeriod (ref : String) := ReturnsAndCollectionLaw.overlappingDays ref 12
set_option maxRecDepth 40000 in
theorem disability_boundary :
    disabilityDays "30362.1" "30362" (interruptedPeriod "30362") = some 5 ∧
    disabilityDays "30362.1" "30362" (interruptedPeriod "30178.3") = none := by
  decide +kernel

end TaxLaw.StateProcedureLaw

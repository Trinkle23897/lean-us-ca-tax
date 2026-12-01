import TaxLaw.CheckCaliforniaFinality

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Signed days, counting January 1, 2025 as day 1. Monetary fields are in cents.
    Each installment is the amount then due, not the cumulative balance.
    Use effective payment dates after any recognized excuses or modifications. -/
structure PaymentPlan where
  account : Account
  asOf : Int
  principalInterestAndApplicablePenaltiesAtEntry : Nat
  writtenAgreementForAgreedPeriod : Bool
  agreedDay : Int
  bothConsentToAmendment : Bool
  installments : List (Int × Nat)
  paymentsCredited : List (Int × Nat)
  otherUnexcusedBreachDays : List Int
  outstandingPrincipalCents : Nat
  outstandingInterestCents : Nat
  outstandingPenaltiesCents : Nat
  agencyFoundJeopardy : Bool
  outstandingTerminationNoticeMailedDay : Option Int
  explainsBasis : Bool
  statesRightToAdministrativeReview : Bool
  withoutNoticeTerminationEffectiveDay : Option Int
  administrativeReviewRequested : Bool
  taxDueDay : Int
  taxBillDueDay : Int
  noticeOfDeterminationOrRedeterminationFinalDay : Option Int
  consecutiveHolidaysAtDay45 : Nat
  penaltySection : String
  penaltyPaidCents : Nat
  penaltyStillOwedCents : Nat
  remainingTermsOtherThanSubjectPenalty : List String
  fraud : Bool
  deriving Repr, ToJson, FromJson

def breachedBy (x : PaymentPlan) (d : Int) : Bool :=
  x.otherUnexcusedBreachDays.any (· ≤ d) || x.installments.any (fun i =>
    i.1 ≤ d && paidThrough i.1 x.paymentsCredited < paidThrough i.1 x.installments)

def performedThrough (x : PaymentPlan) (d : Int) : Prop :=
  (∀ t ∈ x.otherUnexcusedBreachDays, d < t) ∧
  ∀ i ∈ x.installments, i.1 ≤ d → ∀ owe paid,
    paymentLedger i.1 x.installments owe → paymentLedger i.1 x.paymentsCredited paid → owe ≤ paid

theorem breach_agrees (x : PaymentPlan) (d : Int) :
    breachedBy x d = true ↔ ¬performedThrough x d := by
  simp [breachedBy,performedThrough, ← paid_agrees]
  grind

def reliefStart (p : Account) (x : PaymentPlan) : Option Int :=
  if p = .sales then some x.taxDueDay else if p = .privateRail then some x.taxBillDueDay
  else x.noticeOfDeterminationOrRedeterminationFinalDay

def reliefTrigger (p : Account) (x : PaymentPlan) (t : Int) : Prop :=
  (p = .sales ∧ t = x.taxDueDay) ∨ (p = .privateRail ∧ t = x.taxBillDueDay) ∨
  (p ≠ .privateRail ∧ p ≠ .sales ∧ x.noticeOfDeterminationOrRedeterminationFinalDay = some t)

theorem reliefStart_agrees (p : Account) (x : PaymentPlan) (t : Int) :
    reliefStart p x = some t ↔ reliefTrigger p x t := by
  unfold reliefStart reliefTrigger
  grind

def signedPlan (x : PaymentPlan) : Bool :=
  x.writtenAgreementForAgreedPeriod && x.agreedDay ≤ x.asOf

def waiveFinality (p : Account) (s : String) (x : PaymentPlan) : Bool :=
  signedPlan x && !x.fraud && x.penaltySection == s && !breachedBy x x.asOf &&
    (reliefStart p x).any (fun t => t ≤ x.agreedDay && x.agreedDay ≤ t + 45 + x.consecutiveHolidaysAtDay45) &&
    x.outstandingPrincipalCents + x.outstandingInterestCents == 0 &&
    x.outstandingPenaltiesCents == x.penaltyStillOwedCents && x.remainingTermsOtherThanSubjectPenalty.isEmpty

def completedTimelyPlan (p : Account) (s : String) (x : PaymentPlan) : Prop :=
  performedThrough x x.asOf ∧ x.penaltySection = s ∧ ¬x.fraud ∧
  (∃ t, reliefTrigger p x t ∧ 0 ≤ x.agreedDay - t ∧ x.agreedDay - t ≤ 45 + x.consecutiveHolidaysAtDay45) ∧
  x.outstandingInterestCents = 0 ∧ x.outstandingPrincipalCents = 0 ∧
  x.outstandingPenaltiesCents = x.penaltyStillOwedCents ∧ x.remainingTermsOtherThanSubjectPenalty = [] ∧
  x.writtenAgreementForAgreedPeriod ∧ x.agreedDay ≤ x.asOf

theorem waiveFinality_agrees (p : Account) (s : String) (x : PaymentPlan) :
    waiveFinality p s x = true ↔ completedTimelyPlan p s x := by
  unfold waiveFinality completedTimelyPlan signedPlan
  simp only [← reliefStart_agrees]
  have h := breach_agrees x x.asOf
  cases reliefStart p x <;> simp <;> grind

inductive Cancellation where
  | mailExplainingCauseAndReviewRight | noticeExcused | subdivisionBDisplaced
  deriving Repr, ToJson, DecidableEq

def cancellation (p : Account) (jeopardy : Bool) : Cancellation :=
  if !jeopardy || p == .energy then .mailExplainingCauseAndReviewRight
  else if p == .timber || p == .privateRail then .noticeExcused
  else .subdivisionBDisplaced

def statutoryTrack (p : Account) (jeopardy : Bool) : Cancellation → Prop
  | .mailExplainingCauseAndReviewRight => p = .energy ∨ ¬jeopardy
  | .noticeExcused => jeopardy ∧ (p = .privateRail ∨ p = .timber)
  | .subdivisionBDisplaced => jeopardy ∧ p ≠ .energy ∧ p ≠ .privateRail ∧ p ≠ .timber

theorem planCancellation_agrees (p : Account) (j : Bool) (c : Cancellation) :
    cancellation p j = c ↔ statutoryTrack p j c := by
  cases c <;> simp [cancellation,statutoryTrack] <;> grind

def afterTermination (delay : Int) (c : Cancellation) (x : PaymentPlan) : Bool :=
  if c == .subdivisionBDisplaced then false else
    (x.outstandingTerminationNoticeMailedDay.any fun n =>
      n ≥ x.agreedDay && breachedBy x n && x.explainsBasis && x.statesRightToAdministrativeReview &&
      n + delay ≤ x.asOf) ||
    (c == .noticeExcused && x.withoutNoticeTerminationEffectiveDay.any fun t =>
      x.agreedDay ≤ t && breachedBy x t && t ≤ x.asOf)

def terminatedUnderB (delay : Int) (c : Cancellation) (x : PaymentPlan) : Prop :=
  (c = .noticeExcused ∧ ∃ t, x.withoutNoticeTerminationEffectiveDay = some t ∧
    x.agreedDay ≤ t ∧ t ≤ x.asOf ∧ ¬performedThrough x t) ∨
  (c ≠ .subdivisionBDisplaced ∧ x.statesRightToAdministrativeReview ∧ x.explainsBasis ∧
    ∃ n, x.outstandingTerminationNoticeMailedDay = some n ∧ ¬performedThrough x n ∧
      x.agreedDay ≤ n ∧ x.asOf - n ≥ delay)

theorem termination_agrees (delay : Int) (c : Cancellation) (x : PaymentPlan) :
    afterTermination delay c x = true ↔ terminatedUnderB delay c x := by
  simp only [afterTermination,terminatedUnderB,← breach_agrees]
  cases x.outstandingTerminationNoticeMailedDay <;>
    cases x.withoutNoticeTerminationEffectiveDay <;> simp <;> grind

structure PlanEffect where
  mayOfferWrittenTermsForCents : Nat
  mayAlterByConsent : Bool
  terminationProcedure : Cancellation
  defaultGroundForTerminationUnderB : Bool
  voidUnderB : Bool
  acceleratedUnderBCents : Nat
  agencyMustProvideReviewProcedures : Bool
  reviewRequiredWithoutCollectionStay : Bool
  unpaidPenaltyMustRelieveCents : Nat
  paidPenaltyMustRelieveCents : Nat
  deriving Repr, ToJson, DecidableEq

def paymentPlanRun (p : Account) (s : String) (x : PaymentPlan) : Outcome PlanEffect :=
  let c := cancellation p x.agencyFoundJeopardy
  let signed := signedPlan x
  let ended := signed && afterTermination 15 c x
  let waived := waiveFinality p s x
  ordinaryWhen (x.account == p && x.principalInterestAndApplicablePenaltiesAtEntry > 0 &&
    x.asOf ≥ 1 && x.asOf ≤ 365)
    ⟨x.principalInterestAndApplicablePenaltiesAtEntry,signed && !ended && x.bothConsentToAmendment,
     c,signed && breachedBy x x.asOf && c != .subdivisionBDisplaced,ended,
     if ended then x.outstandingPrincipalCents+x.outstandingInterestCents+x.outstandingPenaltiesCents else 0,
     true,signed && afterTermination 0 c x && x.administrativeReviewRequested,
     if waived then x.penaltyStillOwedCents else 0,if waived then x.penaltyPaidCents else 0⟩

def paymentPlanLaw (p : Account) (s : String) (x : PaymentPlan) : Outcome PlanEffect → Prop :=
  let signed := x.agreedDay ≤ x.asOf ∧ x.writtenAgreementForAgreedPeriod
  effectLaw (0 < x.asOf ∧ x.asOf < 366 ∧ p = x.account ∧ x.principalInterestAndApplicablePenaltiesAtEntry ≠ 0)
    fun r =>
      r.mayOfferWrittenTermsForCents = x.principalInterestAndApplicablePenaltiesAtEntry ∧
      statutoryTrack p x.agencyFoundJeopardy r.terminationProcedure ∧
      (r.voidUnderB ↔ signed ∧ terminatedUnderB 15 r.terminationProcedure x) ∧
      (r.mayAlterByConsent ↔ x.bothConsentToAmendment ∧ signed ∧ ¬r.voidUnderB) ∧
      (r.defaultGroundForTerminationUnderB ↔ signed ∧ r.terminationProcedure ≠ .subdivisionBDisplaced ∧
        ¬performedThrough x x.asOf) ∧
      (r.voidUnderB → r.acceleratedUnderBCents = x.outstandingPenaltiesCents + x.outstandingInterestCents +
        x.outstandingPrincipalCents) ∧ (¬r.voidUnderB → r.acceleratedUnderBCents = 0) ∧
      r.agencyMustProvideReviewProcedures ∧
      (r.reviewRequiredWithoutCollectionStay ↔ x.administrativeReviewRequested ∧ signed ∧
        terminatedUnderB 0 r.terminationProcedure x) ∧
      (completedTimelyPlan p s x → r.paidPenaltyMustRelieveCents = x.penaltyPaidCents ∧
        r.unpaidPenaltyMustRelieveCents = x.penaltyStillOwedCents) ∧
      (¬completedTimelyPlan p s x → r.paidPenaltyMustRelieveCents + r.unpaidPenaltyMustRelieveCents = 0)

theorem paymentPlan_agrees (p : Account) (s : String) (x : PaymentPlan) (y : Outcome PlanEffect) :
    paymentPlanRun p s x = y ↔ paymentPlanLaw p s x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c,d,e,f,g,h,i,j⟩
    simp only [PlanEffect.mk.injEq,← waiveFinality_agrees,← breach_agrees,← planCancellation_agrees,← termination_agrees]
    rw [bool_equivalence _ b,bool_equivalence _ d,bool_equivalence _ e,bool_equivalence _ h]
    have hs : (x.agreedDay ≤ x.asOf ∧ x.writtenAgreementForAgreedPeriod) ↔ signedPlan x := by
      simp [signedPlan, and_comm]
    rw [hs]
    cases signedPlan x <;> cases waiveFinality p s x <;> simp <;> grind

def planExample (p : Account) (s : String) : PaymentPlan :=
  ⟨p,150,1100,true,75,false,[(99,500),(129,500)],[(98,501),(129,499)],[],0,0,100,
    false,none,false,false,none,false,30,30,some 30,0,s,0,100,[],false⟩

def agreementRule (p : Account) (s : String) : Rule :=
  rule (paymentPlanLaw p s) (paymentPlanRun p s) (paymentPlan_agrees p s) (planExample p s)

theorem deadlines_and_partial_performance :
    let x := planExample .sales "6565"
    waiveFinality .sales "6565" x ∧
    ¬waiveFinality .sales "6565" {x with agreedDay := 76} ∧
    ¬waiveFinality .sales "6565" {x with paymentsCredited := [(99,499),(100,501)]} ∧
    ¬waiveFinality .sales "6565" {x with fraud := true} := by decide +kernel

theorem termination_needs_fifteen_days :
    let x := { planExample .energy "40096" with
      paymentsCredited := [], outstandingTerminationNoticeMailedDay := some 136,
      explainsBasis := true, statesRightToAdministrativeReview := true }
    afterTermination 0 (cancellation .energy true) x ∧
    ¬afterTermination 15 (cancellation .energy true) x ∧
    afterTermination 15 (cancellation .energy true) {x with asOf := 151} ∧
    ¬afterTermination 15 (cancellation .sales true) {x with asOf := 151} ∧
    afterTermination 15 (cancellation .timber true) {x with withoutNoticeTerminationEffectiveDay := some 141} := by
  decide +kernel

end TaxLaw.CheckCalifornia

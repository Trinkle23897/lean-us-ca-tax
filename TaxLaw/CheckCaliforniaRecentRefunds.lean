import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)
open California.Statute (plusDays)
open Procedure (months)

inductive RefundGround where
  | reducedValue | rollCorrection | cancellation | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure RefundFile where
  authorizedArticleTaxOrAssessmentRefundCents : Nat
  postPaymentGround : RefundGround
  transferredSinceLevyFiscalYearBegan : Bool
  supervisorsApproved5105 : Bool
  exemptionSectionTimes1000 : Option Nat
  requiresAssesseeOrOccupantQualification : Bool
  deriving Repr, ToJson, FromJson

structure Payee where
  maySubstituteLatestRollOwner5104 : Bool
  withoutClaimMayPayAssesseeOrLatestRollOwner5105 : Bool
  withoutClaimMayPayVeteranOrSurvivingSpouse5108 : Bool
  withoutClaimMayPayAssessee5109 : Bool
  deriving DecidableEq, Repr, ToJson

def payeeRun (x : RefundFile) : Outcome Payee :=
  let small := x.authorizedArticleTaxOrAssessmentRefundCents < 1000000
  let retained := small && !x.transferredSinceLevyFiscalYearBegan
  let sectionNo := x.exemptionSectionTimes1000.getD 0
  ordinaryWhen (x.authorizedArticleTaxOrAssessmentRefundCents > 0)
    ⟨retained && x.postPaymentGround != .other,retained && x.supervisorsApproved5105,
     sectionNo == 205500,small && x.requiresAssesseeOrOccupantQualification &&
     201000 ≤ sectionNo && sectionNo ≤ 242000 && sectionNo != 205500⟩

def payeeLaw (x : RefundFile) : Outcome Payee → Prop :=
  let under := x.authorizedArticleTaxOrAssessmentRefundCents ≤ 999999
  effectLaw (x.authorizedArticleTaxOrAssessmentRefundCents ≠ 0) fun v =>
    (v.maySubstituteLatestRollOwner5104 ↔ under ∧ ¬x.transferredSinceLevyFiscalYearBegan ∧
      x.postPaymentGround ∈ [RefundGround.cancellation,.rollCorrection,.reducedValue]) ∧
    (v.withoutClaimMayPayAssesseeOrLatestRollOwner5105 ↔ x.supervisorsApproved5105 ∧
      under ∧ ¬x.transferredSinceLevyFiscalYearBegan) ∧
    (v.withoutClaimMayPayVeteranOrSurvivingSpouse5108 ↔ x.exemptionSectionTimes1000 = some 205500) ∧
    (v.withoutClaimMayPayAssessee5109 ↔ x.requiresAssesseeOrOccupantQualification ∧ under ∧
      ∃ n, x.exemptionSectionTimes1000 = some n ∧ n ≠ 205500 ∧ 201000 ≤ n ∧ n ≤ 242000)

theorem payee_agrees (x : RefundFile) (y : Outcome Payee) :
    payeeRun x = y ↔ payeeLaw x y := by
  apply effect_agrees
  · simp; omega
  · rintro ⟨a,b,c,d⟩
    rw [Payee.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,
      bool_equivalence _ c,bool_equivalence _ d]
    have grounds : x.postPaymentGround ≠ .other ↔
        x.postPaymentGround ∈ [RefundGround.cancellation,.rollCorrection,.reducedValue] := by
      cases x.postPaymentGround <;> simp
    rw [← grounds]
    have below : x.authorizedArticleTaxOrAssessmentRefundCents < 1000000 ↔
        x.authorizedArticleTaxOrAssessmentRefundCents ≤ 999999 := by omega
    cases x.exemptionSectionTimes1000 <;> simp [below,and_assoc,and_left_comm,and_comm]

def noClaim (n : Nat) : Rule := rule payeeLaw payeeRun payee_agrees
  ⟨999999,.rollCorrection,false,true,some n,true⟩

theorem veterans_not_subject_to_small_amount_ceiling :
    payeeRun ⟨1000000,.rollCorrection,false,true,some 205500,true⟩ =
      .ordinary ⟨false,false,true,false⟩ ∧
    payeeRun ⟨999999,.cancellation,true,true,some 214000,true⟩ =
      .ordinary ⟨false,false,false,true⟩ := by decide +kernel

inductive Author where
  | payer | guardian | executor | trustee | administrator | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure ClaimFile where
  paid : Date
  submitted : Option Date
  verifiedBy : Author
  veterans205_5 : Bool
  notice2635Mailed : Option Date
  agreement532_1End : Option Date
  notice4836a : Option Date
  articleCancellationProducesRefund : Bool
  auditorProcessingRefund : Bool
  notice5086_2 : Option Date
  application1603 : Bool
  deriving Repr, ToJson, FromJson

def validClaimFile (x : ClaimFile) :=
  x.paid.valid && x.submitted.all (fun d => d.valid && d.stamp ≥ x.paid.stamp && d.year ≥ 2025) &&
    x.notice2635Mailed.all (·.valid) && x.agreement532_1End.all (·.valid) &&
    x.notice4836a.all (·.valid) && x.notice5086_2.all (·.valid)

def optionalDate (adjust : Date → Date) (d : Option Date) :=
  (d.map (fun day => (adjust day).stamp)).getD 0

def alternatives (x : ClaimFile) : List Nat :=
  [(months x.paid (if x.veterans205_5 then 96 else 48)).stamp,
    optionalDate (plusDays 60) x.notice4836a] ++
   if x.veterans205_5 then [] else
    [optionalDate id x.agreement532_1End,optionalDate (fun d => months d 12) x.notice2635Mailed]

def finalDay (x : ClaimFile) :=
  (alternatives x).foldl max 0

def lastClaimDay (x : ClaimFile) (day : Nat) : Prop :=
  day ∈ alternatives x ∧ ∀ n ∈ alternatives x, n ≤ day

theorem claim_end_agrees (x : ClaimFile) (d : Nat) :
    finalDay x = d ↔ lastClaimDay x d := by
  unfold finalDay lastClaimDay alternatives
  cases x.veterans205_5 <;> simp <;> grind

structure ClaimLimits where
  mustWriteToPayerWithRefundRightAndInstructionsIfNotProcessing : Bool
  cancellationSafeHarborThrough : Option Date
  ordinaryOrVeteranLastDay : Option Nat
  verifiedAndTimely : Option Bool
  deriving DecidableEq, Repr, ToJson

def cancellationEnd (x : ClaimFile) :=
  if x.articleCancellationProducesRefund then x.notice5086_2.map (plusDays 60) else none

def limits (x : ClaimFile) : ClaimLimits :=
  let alt := cancellationEnd x
  let general := if x.application1603 then none else some (finalDay x)
  let filed := x.submitted.bind fun d =>
    if x.verifiedBy == .other then some false
    else if alt.any (fun t => (x.notice5086_2.getD t).stamp ≤ d.stamp && d.stamp ≤ t.stamp)
    then some true else general.map (fun t => decide (d.stamp ≤ t))
  ⟨x.articleCancellationProducesRefund && !x.auditorProcessingRefund,alt,general,filed⟩

def limitFacts (x : ClaimFile) (a : ClaimLimits) : Prop :=
  (a.mustWriteToPayerWithRefundRightAndInstructionsIfNotProcessing ↔
    ¬x.auditorProcessingRefund ∧ x.articleCancellationProducesRefund) ∧
  a.cancellationSafeHarborThrough = cancellationEnd x ∧
  (∀ t, a.ordinaryOrVeteranLastDay = some t ↔ lastClaimDay x t ∧ ¬x.application1603) ∧
  a.verifiedAndTimely = x.submitted.bind (fun d =>
    if x.verifiedBy = .other then some false
    else if x.articleCancellationProducesRefund &&
      x.notice5086_2.any (fun t => t.stamp ≤ d.stamp && d.stamp ≤ (plusDays 60 t).stamp) then some true
    else (if x.application1603 then none else some (finalDay x)).map (fun t => decide (d.stamp ≤ t)))

theorem limits_agree (x : ClaimFile) (v : ClaimLimits) :
    limits x = v ↔ limitFacts x v := by
  have h : ∀ d : Date, ((cancellationEnd x).any
      (fun t => (x.notice5086_2.getD t).stamp ≤ d.stamp && d.stamp ≤ t.stamp)) =
      (x.articleCancellationProducesRefund &&
        x.notice5086_2.any (fun t => t.stamp ≤ d.stamp && d.stamp ≤ (plusDays 60 t).stamp)) := by
    intro d
    unfold cancellationEnd
    cases x.articleCancellationProducesRefund <;> cases x.notice5086_2 <;> simp
  rcases v with ⟨p,t,a,d⟩
  simp only [limits,limitFacts,ClaimLimits.mk.injEq,←claim_end_agrees,h]
  rw [bool_equivalence _ p,option_iff_some _ a]
  cases x.application1603 <;> simp <;> grind

def filingRun (cancellation : Bool) (x : ClaimFile) :=
  recordWhen (!cancellation || x.articleCancellationProducesRefund) (validClaimFile x)
    "Confirm the payment, claim and notice dates." (limits x)
def filingLaw (cancellation : Bool) (x : ClaimFile) :=
  recordLaw (cancellation → x.articleCancellationProducesRefund) (validClaimFile x)
    "Confirm the payment, claim and notice dates." (limitFacts x)

theorem filing_agrees (c : Bool) (x : ClaimFile) (y : Outcome ClaimLimits) :
    filingRun c x = y ↔ filingLaw c x y := by
  apply record_agrees
  · simp; grind
  · rfl
  · exact limits_agree x

def countyClaim (c : Bool) : Rule := rule (filingLaw c) (filingRun c) (filing_agrees c)
  ⟨⟨2020,5,1⟩,some ⟨2025,6,30⟩,.trustee,false,none,none,none,true,false,some ⟨2025,5,1⟩,false⟩

end TaxLaw.CheckCalifornia.Recent

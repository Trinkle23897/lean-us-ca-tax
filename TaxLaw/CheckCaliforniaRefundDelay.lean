import TaxLaw.CheckCaliforniaRefundSuits
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

structure SuitPosition where
  paymentRecord : Nat
  claimantID : Nat
  plaintiffID : Nat
  defendant : DefendantAuthority
  groundsPressed : List String
  amountSoughtCents : Nat
  deriving Repr, ToJson, FromJson

def withinClaim (p : Account) (o : RefundOrigin) (grounds : List String)
    (maximum paymentRecord : Nat) (x : SuitPosition) : Bool :=
  x.paymentRecord == paymentRecord && x.claimantID == x.plaintiffID && x.defendant == refundAuthority p o &&
    x.groundsPressed.any (fun s => !s.toList.all Char.isWhitespace) && includesAll grounds x.groundsPressed &&
    1 ≤ x.amountSoughtCents && x.amountSoughtCents ≤ maximum

def originalGrounds (p : Account) (o : RefundOrigin) (grounds : List String)
    (maximum paymentRecord : Nat) (x : SuitPosition) : Prop :=
  paymentRecord = x.paymentRecord ∧ x.plaintiffID = x.claimantID ∧ x.defendant = refundAuthority p o ∧
    (∀ g ∈ x.groundsPressed, g ∈ grounds) ∧ (∃ s ∈ x.groundsPressed, s.toList.all Char.isWhitespace = false) ∧
    x.amountSoughtCents ≠ 0 ∧ maximum ≥ x.amountSoughtCents

theorem withinClaim_agrees (p : Account) (o : RefundOrigin) (grounds : List String)
    (maximum paymentRecord : Nat) (x : SuitPosition) :
    withinClaim p o grounds maximum paymentRecord x = true ↔ originalGrounds p o grounds maximum paymentRecord x := by
  simp [withinClaim,originalGrounds,includesAll_iff]; grind

inductive DelayRemedy where
  | refundSuit | otaAppeal | interestSuit
  deriving Repr, DecidableEq, ToJson, FromJson

structure PendingRefund where
  claim : SuitClaim
  interestClaimDate : Option Date
  interestGrounds : List String
  refundClaimed : Nat
  interestClaimed : Nat
  /-- Only mailings that preceded the procedural step are included. -/
  mailedClaimActionBeforeStep : Bool
  mailedInterestDisallowanceBeforeStep : Bool
  bankruptcyUnderTitle11 : Bool
  trusteeRequestedEstateRefund : Bool
  appealFiledWithOTA : Bool
  step : SuitPosition
  stepDate : Date
  deriving Repr, ToJson, FromJson

def waitingStart (a : DelayRemedy) (x : PendingRefund) :=
  if a == .interestSuit then x.interestClaimDate else x.claim.filed

def waitingEnd (p : Account) (a : DelayRemedy) (x : PendingRefund) (d : Date) : Date :=
  if p == .income && a != .interestSuit && x.bankruptcyUnderTitle11 && x.trusteeRequestedEstateRefund then
    Statute.plusDays 120 d
  else Statute.tomorrow (Procedure.months d 6)

def firstSilentDay (p : Account) (a : DelayRemedy) (x : PendingRefund) (d : Date) : Prop :=
  let bankruptcy := x.trusteeRequestedEstateRefund ∧ x.bankruptcyUnderTitle11 ∧ p = .income ∧ a ≠ .interestSuit
  ∃ filed, ((a = .interestSuit ∧ x.interestClaimDate = some filed) ∨
            (a ≠ .interestSuit ∧ x.claim.filed = some filed)) ∧
     ((bankruptcy ∧ Statute.plusDays 120 filed = d) ∨
      (¬bankruptcy ∧ Statute.tomorrow (Procedure.months filed 6) = d))

theorem silentDate_agrees (p : Account) (a : DelayRemedy) (x : PendingRefund) (d : Date) :
    (waitingStart a x).map (waitingEnd p a x) = some d ↔ firstSilentDay p a x d := by
  unfold waitingStart firstSilentDay
  by_cases i : a = .interestSuit
  · simp [i,waitingEnd]
  · by_cases b : x.trusteeRequestedEstateRefund ∧ x.bankruptcyUnderTitle11 ∧ p = .income
    · simp [i,waitingEnd,b.1,b.2.1,b.2.2]
    · have no : ¬ (p = .income ∧ x.bankruptcyUnderTitle11 = true ∧ x.trusteeRequestedEstateRefund = true) := by grind
      simp [i,waitingEnd,b,no,and_assoc]

def permittedStep (p : Account) (a : DelayRemedy) (x : PendingRefund) : Bool :=
  match a with
  | .otaAppeal => x.appealFiledWithOTA && x.step.paymentRecord == x.claim.paymentRecord && x.step.plaintiffID == x.step.claimantID
  | .refundSuit => withinClaim p x.claim.article x.claim.individualGrounds x.refundClaimed x.claim.paymentRecord x.step
  | .interestSuit => withinClaim p x.claim.article x.interestGrounds x.interestClaimed x.claim.paymentRecord x.step

def permissibleStep (p : Account) (a : DelayRemedy) (x : PendingRefund) : Prop :=
  match a with
  | .otaAppeal => x.step.claimantID = x.step.plaintiffID ∧ x.claim.paymentRecord = x.step.paymentRecord ∧ x.appealFiledWithOTA
  | .refundSuit => originalGrounds p x.claim.article x.claim.individualGrounds x.refundClaimed x.claim.paymentRecord x.step
  | .interestSuit => originalGrounds p x.claim.article x.interestGrounds x.interestClaimed x.claim.paymentRecord x.step

theorem step_agrees (p : Account) (a : DelayRemedy) (x : PendingRefund) :
    permittedStep p a x = true ↔ permissibleStep p a x := by
  cases a <;> simp [permittedStep,permissibleStep,withinClaim_agrees]; grind

structure SilenceRights where
  firstDayIfSilenceContinues : Option Date
  claimantMayTreatAsDenied : Bool
  proposedStepAuthorizedUnderThisSection : Bool
  remedy : DelayRemedy
  deriving Repr, DecidableEq, ToJson

def silenceRun (p : Account) (a : DelayRemedy) (x : PendingRefund) : Outcome SilenceRights :=
  let first := (waitingStart a x).map (waitingEnd p a x)
  let notified := if a == .interestSuit then x.mailedInterestDisallowanceBeforeStep else x.mailedClaimActionBeforeStep
  let ready := !notified && first.any (fun d => d.stamp ≤ x.stepDate.stamp) &&
    refundPaper p x.claim x.stepDate && (a != .interestSuit || x.interestClaimed > 0)
  recordWhen (p == x.claim.form.account && x.stepDate.year == 2025)
    (claimDates x.claim && x.stepDate.valid && (a != .interestSuit || x.interestClaimDate.all Date.valid))
    "Claim and proceeding dates" ⟨first,ready,ready && permittedStep p a x,a⟩

def silenceLaw (p : Account) (a : DelayRemedy) (x : PendingRefund) : Outcome SilenceRights → Prop :=
  recordLaw (x.stepDate.year = 2025 ∧ x.claim.form.account = p)
    (validDocket x.claim ∧ x.stepDate.valid ∧ (a = .interestSuit → ∀ d, x.interestClaimDate = some d → d.valid))
    "Claim and proceeding dates" fun r =>
      (∀ d, r.firstDayIfSilenceContinues = some d ↔ firstSilentDay p a x d) ∧
      (r.claimantMayTreatAsDenied ↔ administrativeClaim p x.claim x.stepDate ∧
        (∃ d, r.firstDayIfSilenceContinues = some d ∧ d.stamp ≤ x.stepDate.stamp) ∧
        (a = .interestSuit → x.interestClaimed ≠ 0 ∧ ¬x.mailedInterestDisallowanceBeforeStep) ∧
        (a ≠ .interestSuit → ¬x.mailedClaimActionBeforeStep)) ∧
      (r.proposedStepAuthorizedUnderThisSection ↔ r.claimantMayTreatAsDenied ∧ permissibleStep p a x) ∧
      r.remedy = a

theorem silence_agrees (p : Account) (a : DelayRemedy) (x : PendingRefund) (y : Outcome SilenceRights) :
    silenceRun p a x = y ↔ silenceLaw p a x y := by
  apply record_agrees
  · simp; grind
  · cases x.interestClaimDate <;> simp [claimDates_agrees] <;> grind
  · rintro ⟨d,b,c,m⟩
    rw [SilenceRights.mk.injEq,bool_equivalence _ b,bool_equivalence _ c]
    simp only [← silentDate_agrees,← option_iff_some,← refundPaper_agrees,← step_agrees]
    cases (waitingStart a x).map (waitingEnd p a x) <;> cases d <;> simp <;> grind

def waitingClaim (p : Account) (a : DelayRemedy) : PendingRefund :=
  let c := sampleSuitClaim p
  let interest := ["delayed refund"]
  ⟨c,some ⟨2025,1,12⟩,interest,7000,500,false,false,false,false,
    a == .otaAppeal,⟨c.paymentRecord,1,1,refundAuthority p c.article,if a == .interestSuit then interest else c.individualGrounds,500⟩,
    ⟨2025,7,15⟩⟩

def refundSilence (p : Account) (a : DelayRemedy) : Rule :=
  rule (silenceLaw p a) (silenceRun p a) (silence_agrees p a) (waitingClaim p a)

theorem before_mailing_and_original_grounds :
    let x := waitingClaim .income .refundSuit
    silenceRun .income .refundSuit {x with mailedClaimActionBeforeStep := true} =
      .ordinary ⟨some ⟨2025,7,11⟩,false,false,.refundSuit⟩ ∧
    silenceRun .income .refundSuit {x with step := {x.step with groundsPressed := ["new"]}} =
      .ordinary ⟨some ⟨2025,7,11⟩,true,false,.refundSuit⟩ ∧
    silenceRun .income .refundSuit
      { x with bankruptcyUnderTitle11 := true, trusteeRequestedEstateRefund := true, stepDate := ⟨2025,5,10⟩ } =
      .ordinary ⟨some ⟨2025,5,10⟩,true,true,.refundSuit⟩ := by decide +kernel

theorem correct_recipient_for_appeal :
    silenceRun .income .otaAppeal {waitingClaim .income .otaAppeal with appealFiledWithOTA := false} =
      .ordinary ⟨some ⟨2025,7,11⟩,true,false,.otaAppeal⟩ := by decide +kernel

end TaxLaw.CheckCalifornia

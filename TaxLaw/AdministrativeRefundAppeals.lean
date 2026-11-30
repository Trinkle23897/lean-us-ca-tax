import TaxLaw.FranchiseIncompleteClaims
import TaxLaw.IncomeLitigation
import TaxLaw.RefundReview
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

inductive PetitionParty where
  | taxpayer | ftb | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CorrectedClaim where
  informationReceived : Date
  clearlyEstablishedCents : Nat
  taxDueUnderPartCents : Nat
  deriving Repr, ToJson, FromJson
-- Dates refer to one perfected claim. For interest, steps.filed is the
-- day interest was claimed. steps.brought is the observation or suit date.
-- If the principal filing preceded payment, provide the §19322.1 ledger.
-- steps.disallowed is the action under review (before §19324(b) revision).
structure RefundDocket where
  steps : LiteralLaw.CourtSteps
  originalPartial : Option UnpaidIncomeTax
  lastPrescribedReturnDate : Date
  payment : LiteralLaw.PaidTax
  paidCents : Nat
  denial : Option Date
  claimsAssessedTaxVoid : Bool
  writtenAppealToBoard : Option Date
  appealAfterSameDayMail : Option Bool
  decided : Option Date
  petition : Option Date
  petitioner : PetitionParty
  rehearingOpinion : Option Date
  corrected : Option CorrectedClaim
  -- Supply certified closures for a filing period subject to rollover.
  -- None requests the nominal statutory calculation.
  administrativeClosures : Option (List Date)
  courtClosures : Option (List Date)
  deriving Repr, ToJson, FromJson

def withClosures (d : Date) : Option (List Date) → Option Date
  | none => if d.valid then some d else none
  | some closed => if closed.all Date.valid then Returns.following d closed else none
def observedDocket (interest : Bool) (q : RefundDocket) :=
  let x := q.steps
  x.refundOrCredit && LiteralLaw.chronology x &&
    q.payment.on.valid && q.lastPrescribedReturnDate.valid && q.payment.on.stamp ≤ x.brought.stamp &&
    (q.writtenAppealToBoard.toList ++ q.decided.toList ++ q.petition.toList ++
     q.rehearingOpinion.toList).all Date.valid &&
    q.writtenAppealToBoard.all (fun d => x.agencyNoticeMailed != some d || q.appealAfterSameDayMail.isSome) &&
    x.agencyNoticeMailed.all (fun sent => (withClosures (plusDays 90 sent) q.administrativeClosures).isSome) &&
    q.decided.all (fun d => (withClosures (plusDays 30 d) q.administrativeClosures).isSome) &&
    q.originalPartial.all (fun p => completeTaxPayment p == some q.payment.on &&
       q.paidCents == p.taxAssessedOrAssertedCents &&
       if interest then q.payment.on.stamp ≤ x.filed.stamp else x.filed == q.payment.on) &&
    q.denial.all (fun d => d.valid && x.filed.stamp ≤ d.stamp && d.stamp ≤ x.brought.stamp &&
      x.agencyNoticeMailed.all (fun sent => d.stamp ≤ sent.stamp))
def refundNotice (q : RefundDocket) :=
  if LiteralLaw.mailed q.steps then q.steps.agencyNoticeMailed else none
def appealLastDay (q : RefundDocket) : Option Date := do
  let start ← refundNotice q
  withClosures (plusDays 90 start) q.administrativeClosures
def waitingEnds (interest : Bool) (q : RefundDocket) :=
  ReleaseRefund.silenceEnds q.steps.filed (!interest && q.steps.bankruptcySubstitution505)
def mailedBeforeAppeal (q : RefundDocket) (day : Date) :=
  (refundNotice q).any (fun d => d.stamp < day.stamp || (d == day && q.appealAfterSameDayMail == some true))
def validRefundAppeal (interest : Bool) (q : RefundDocket) :=
  observedDocket interest q && q.writtenAppealToBoard.any (fun day =>
    day.stamp ≤ q.steps.brought.stamp &&
    if mailedBeforeAppeal q day then
      (!interest || q.denial.isSome) && (appealLastDay q).any (fun endDay => day.stamp ≤ endDay.stamp)
    else !interest && (waitingEnds false q).stamp < day.stamp)
def decisionOn (interest : Bool) (q : RefundDocket) : Option Date := do
  guard (validRefundAppeal interest q)
  let e ← q.writtenAppealToBoard
  let d ← q.decided
  guard (d.valid && e.stamp ≤ d.stamp && d.stamp ≤ q.steps.brought.stamp)
  return d
def rehearingThrough (interest : Bool) (q : RefundDocket) :=
  (decisionOn interest q).bind (fun d => withClosures (plusDays 30 d) q.administrativeClosures)
def properPetition (interest : Bool) (q : RefundDocket) :=
  q.petitioner != .other && q.petition.any (fun d => d.valid && d.stamp ≤ q.steps.brought.stamp &&
     (decisionOn interest q).any (fun start => start.stamp ≤ d.stamp) &&
     (rehearingThrough interest q).any (fun endDay => d.stamp ≤ endDay.stamp))
def finalAppealDay (interest : Bool) (q : RefundDocket) : Option Date := do
  if !(properPetition interest q) then rehearingThrough interest q
  else
    let submitted ← q.petition
    let d ← q.rehearingOpinion
    guard (d.valid && submitted.stamp ≤ d.stamp && d.stamp ≤ q.steps.brought.stamp)
    return plusDays 30 d
def isFinalRefundAction (interest : Bool) (q : RefundDocket) :=
  let through := if validRefundAppeal interest q then finalAppealDay interest q else appealLastDay q
  observedDocket interest q && through.any (fun d => d.stamp < q.steps.brought.stamp)
def inAppeal (interest : Bool) (q : RefundDocket) :=
  validRefundAppeal interest q && !isFinalRefundAction interest q
def suitPeriodData (q : RefundDocket) : LiteralLaw.FTBPeriod :=
  ⟨q.lastPrescribedReturnDate,q.payment,refundNotice q,finalAppealDay false q,q.steps.brought⟩
def refundSuitEnds (q : RefundDocket) : Option Date := do
  guard (observedDocket false q)
  withClosures (LiteralLaw.latestDay (suitPeriodData q)) q.courtClosures
def interestSuitEnds (q : RefundDocket) : Option Date := do
  guard (observedDocket true q && q.denial.isSome)
  let start ← if validRefundAppeal true q then finalAppealDay true q else refundNotice q
  withClosures (plusDays 90 start) q.courtClosures
def compelledRevision (q : RefundDocket) : Option (Nat × Nat) := do
  let revised ← q.corrected
  let denied ← q.denial
  let through ← refundSuitEnds q
  let d := revised.informationReceived
  let amount := revised.clearlyEstablishedCents
  guard (d.valid && denied.stamp ≤ d.stamp && d.stamp ≤ q.steps.brought.stamp &&
    0 < amount && amount ≤ q.steps.disallowed)
  ReleaseRefund.compelled ⟨d,through,true,amount,revised.taxDueUnderPartCents⟩
def claimRemaining19306 (q : RefundDocket) :=
  let correction := (compelledRevision q).getD (0,0)
  if isFinalRefundAction false q then
    q.steps.overpaymentClaimed - q.steps.disallowed + correction.1 + correction.2
  else q.steps.overpaymentClaimed

def contestedIncomeRefund : RefundDocket :=
  let step : LiteralLaw.CourtSteps := ⟨true,true,true,.franchise,[],false,⟨true,true,true,true⟩,
    ⟨2025,4,16⟩,⟨2026,3,30⟩,some ⟨2025,5,20⟩,none,[1,2],[1],64000,53000,26000,true,false⟩
  ⟨step,none,⟨2025,4,15⟩,.remitted ⟨2025,4,15⟩,92000,some ⟨2025,5,19⟩,true,
    some ⟨2025,8,18⟩,none,some ⟨2025,10,8⟩,some ⟨2025,11,7⟩,.ftb,some ⟨2025,12,1⟩,
    some ⟨⟨2026,2,20⟩,3000,800⟩,none,none⟩
def silentIncomeRefund : RefundDocket :=
  {contestedIncomeRefund with
    steps := {contestedIncomeRefund.steps with agencyNoticeMailed := none,disallowed := 0}
    denial := none,writtenAppealToBoard := none,decided := none,petition := none
    rehearingOpinion := none,corrected := none}
theorem finality_in_income_and_interest :
    let q := contestedIncomeRefund
    validRefundAppeal false q ∧ !validRefundAppeal true {q with writtenAppealToBoard := some ⟨2025,8,19⟩} ∧
    finalAppealDay true q = some ⟨2025,12,31⟩ ∧
    finalAppealDay true {q with rehearingOpinion := none} = none ∧
    interestSuitEnds q = some ⟨2026,3,31⟩ ∧ refundSuitEnds q = some ⟨2029,4,15⟩ ∧
    compelledRevision q = some (800,2200) ∧ claimRemaining19306 q = 14000 :=
  by decide +kernel
theorem early_appeal_follows_effective_payment :
    let e := silentIncomeRefund
    let q := {e with
       payment := .remitted ⟨2025,6,3⟩,originalPartial := some (payingThrough 3), paidCents := 12000
       steps := {e.steps with filed := ⟨2025,6,3⟩, overpaymentClaimed := 6000}
       writtenAppealToBoard := some ⟨2025,12,4⟩}
    validRefundAppeal false q ∧
    !validRefundAppeal false {q with writtenAppealToBoard := some ⟨2025,12,3⟩} ∧
    !validRefundAppeal false {q with steps := {q.steps with filed := (payingThrough 3).filed}} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw

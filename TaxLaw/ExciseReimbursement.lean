import TaxLaw.ExcisePaymentPlan
import TaxLaw.RecklessCollection

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- Model one charge at a time. Charges on different dates have different
-- claim deadlines. Waived amounts and reimbursements cannot be recovered twice.
inductive CollectionError where
  | levy | withholdingNotice | processing | collection | other
  deriving Repr, ToJson, FromJson, DecidableEq
inductive ChargeType where
  | bank | thirdPartyCheck | customaryCompliance | reasonableOverdraft | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure ChargeClaim where
  error : CollectionError
  causedByAgencyError : Bool
  chargeDirectlyResulted : Bool
  kind : ChargeType
  bankCharge : Bool
  customaryOrReasonable : Bool
  incurred : Date
  incurredCents : Nat
  waivedCents : Nat
  paidCents : Nat
  reimbursedCents : Nat
  answeredAllPriorContacts : Bool
  suppliedAllRequestedProof : Bool
  agencyWaivedForReasonableCause : Bool
  filedInPrescribedForm : Option Date
  received : Option Date
  denied : Bool
  deriving Repr, ToJson, FromJson
def netExpense (q : ChargeClaim) :=
  min (q.incurredCents-q.waivedCents) q.paidCents - q.reimbursedCents
def disputedExpense (src : String) (q : ChargeClaim) :=
  src == "46625" && !q.bankCharge && q.kind != .bank && netExpense q != q.incurredCents
def compensableCharge (q : ChargeClaim) :=
  q.error != .other && q.chargeDirectlyResulted && q.kind != .other &&
   (q.kind == .bank || q.customaryOrReasonable)
def assistanceGiven (q : ChargeClaim) :=
  q.answeredAllPriorContacts && q.suppliedAllRequestedProof
def chargeOnTime (q : ChargeClaim) :=
  q.incurred.valid && q.filedInPrescribedForm.any (fun t =>
    t.valid && Procedure.withinDays (civilDay q.incurred) 90 (civilDay t))
def errorCompensation (src : String) (q : ChargeClaim) : Option Nat :=
  if !(chargeOnTime q && compensableCharge q && q.causedByAgencyError &&
       (assistanceGiven q || q.agencyWaivedForReasonableCause)) then some 0
  else if disputedExpense src q then none else some (netExpense q)
def bankClaimRows (src : String) (q : ChargeClaim) : Plan Effect :=
  let amount := errorCompensation src q
  let canPay := amount.any (· > 0)
  let received := q.received.filter Date.valid
  ⟨src,[
    [clause (compensableCharge q) False (.instruction "May submit a claim for this direct charge in the agency's prescribed form."),
     clause canPay False (.instruction "Agency may grant reimbursement after finding error and prior cooperation or waiver."),
     clause canPay False (.cents (amount.getD 0)),
     clause amount.isNone False (.review "Determine whether §46625's bank-charge net-payment test extends to this third-party charge.")],
    directRow (q.error != .other && q.causedByAgencyError) "Agency error requirement satisfied.",
    [clause (assistanceGiven q) False (.instruction "All contacts answered and sufficient requested proof supplied before the error."),
     clause (!assistanceGiven q) q.agencyWaivedForReasonableCause (.instruction "Prior cooperation missing. Agency may waive for reasonable cause.")],
    [clause q.incurred.valid False (.deadline (California.Statute.plusDays 90 q.incurred)),
     clause received.isSome False (.instruction "Agency must respond within 30 days of receipt."),
     clause received.isSome False (.deadline (California.Statute.plusDays 30 (received.getD q.incurred))),
     clause q.denied False (.instruction "Notify claimant of reasons in writing.")]]⟩

def bankExample : ChargeClaim :=
  ⟨.processing,true,true,.bank,true,true,⟨2025,1,1⟩,9200,1000,8200,200,
   false,false,true,some ⟨2025,4,1⟩,some ⟨2025,4,2⟩,false⟩
theorem expense_requires_timely_filing :
    errorCompensation "30459.4" bankExample = some 8000 ∧
    errorCompensation "30459.4" {bankExample with filedInPrescribedForm := some ⟨2025,4,2⟩} = some 0 ∧
    errorCompensation "30459.4" {bankExample with agencyWaivedForReasonableCause := false} = some 0 :=
  by decide +kernel
theorem payment_limits_recovery (q : ChargeClaim) :
    netExpense q ≤ q.paidCents ∧ netExpense q ≤ q.incurredCents-q.waivedCents := by
  unfold netExpense
  omega

inductive FeeClock where
  | determinationNotice | jeopardyDetermination | refundClaim | refundDenial
  deriving Repr, DecidableEq, ToJson, FromJson
structure HearingExpense where
  incurred : Date
  relatesToHearing : Bool
  staffUnreasonableOnIssue : Bool
  stateUnreasonableOnIssue : Bool
  incurredCents : Nat
  reasonableCents : Nat
  deriving Repr, ToJson, FromJson
structure HearingCosts where
  clock : FeeClock
  clockDate : Date
  finalDecision : Date
  claimFiled : Date
  staffFoundUnreasonable : Bool
  substantialJustificationConsidered : Bool
  mixedIssues : Bool
  expenses : List HearingExpense
  specificAwardCents : Option Nat
  publicFrom : Option Date
  effective : Option Date
  deriving Repr, ToJson, FromJson
def clockApplies (denial : Bool) (c : FeeClock) :=
  match c with
  | .refundClaim => !denial | .refundDenial => denial | _ => true
def eligibleItem (denial state : Bool) (q : HearingCosts) (i : HearingExpense) : TraderRights.FeeItem :=
  ⟨i.relatesToHearing && clockApplies denial q.clock && i.incurred.valid &&
       q.clockDate.valid && q.clockDate.stamp < i.incurred.stamp,
    !q.mixedIssues || (if state then i.stateUnreasonableOnIssue else i.staffUnreasonableOnIssue),
    i.reasonableCents,i.incurredCents,false⟩
def feeEvidence (denial state : Bool) (q : HearingCosts) : TraderRights.StaffFees :=
  ⟨q.finalDecision,q.claimFiled,q.staffFoundUnreasonable && q.substantialJustificationConsidered &&
    q.finalDecision.valid && q.claimFiled.valid,false,false,q.specificAwardCents,
    q.expenses.map (eligibleItem denial state q)⟩
def feeOperativeDate (src : String) (denial : Bool) : Nat :=
  if src == "7091" then 19990101 else if denial then 20010101 else 20000101
def hearingFee (denial state : Bool) (q : HearingCosts) :=
  SharedRemedies.costs (feeOperativeDate "" denial) (feeEvidence denial state q)
def publicationMet (q : HearingCosts) :=
  q.effective.any fun d => q.publicFrom.any fun p => d.valid && p.valid && civilDay p+10 ≤ civilDay d
def hearingCostRows (src : String) (denial state : Bool) (q : HearingCosts) : Plan Effect :=
  let first := feeOperativeDate src denial
  let operative := q.claimFiled.valid && q.claimFiled.stamp ≥ first
  let evidence := feeEvidence denial state q
  let award := SharedRemedies.costs first evidence
  let ceiling := (evidence.items.map (TraderRights.supported false)).sum
  let proposed := q.specificAwardCents
  ⟨src,[
    [clause (award.any (· > 0)) False (.instruction "Entitled to reasonable hearing fees and expenses within the issue and amount limits."),
     clause award.isSome False (.cents (award.getD 0))],
    [clause q.finalDecision.valid False (.deadline (Procedure.months q.finalDecision 12))],
    directRow q.staffFoundUnreasonable "Agency found its staff action unreasonable in its sole discretion.",
    [clause proposed.isSome False (.instruction "Agency specified an award in its sole discretion."),
     clause (proposed.any (· > ceiling)) False (.review "Proposed award exceeds the supported reasonable expenses.")],
    directRow (!q.substantialJustificationConsidered) "Consider whether staff established substantial justification.",
    [clause operative False (.cents ceiling)],
    [clause (clockApplies denial q.clock) False (.instruction "Only expenses incurred after this triggering event qualify."),
     clause (!clockApplies denial q.clock) False (.review (if denial then "Use the refund denial date." else "Use the refund claim date."))],
    directRow q.mixedIssues (if state then "Limit to issues where the state was unreasonable."
                             else "Limit to issues where the staff was unreasonable."),
    [clause proposed.isSome False (.instruction "Make proposed award public for at least ten days before effectiveness."),
     clause (proposed.isSome && !publicationMet q) False (.review "Confirm or complete the ten days of public availability.")],
    directRow operative "Claim filed within the operative period of this text."]⟩
def dividedHearing : HearingCosts :=
  ⟨.refundClaim,⟨2024,2,1⟩,⟨2024,12,31⟩,⟨2025,12,31⟩,true,true,true,
   [⟨⟨2024,2,1⟩,true,true,true,600,500⟩,⟨⟨2024,2,2⟩,true,true,false,400,500⟩],
   some 600,some ⟨2026,3,1⟩,some ⟨2026,3,10⟩⟩
theorem event_and_issue_restrict_fees :
    hearingFee false false dividedHearing = some 400 ∧
    hearingFee true false dividedHearing = some 0 ∧
    hearingFee false true dividedHearing = some 0 ∧
    publicationMet dividedHearing = false := by decide +kernel

-- Keep the exact monetary numerator for fractional-hour costs.
def fraction60 (n : Nat) : Effect :=
  if n % 60 == 0 then .cents (n/60)
  else .instruction (toString n ++ "/60 cents")
structure OfficialInjury where
  agencyPublishedProcedure : Bool
  officerOrEmployee : Bool
  recklessActionOrOmission : Bool
  aggrievedByIt : Bool
  courtCostOfLivingOrSpecialFactor : Bool
  injury : SharedRemedies.Injury
  penaltyOrderedCents : Option Nat
  deriving Repr, ToJson, FromJson
def measuredLoss (e : OfficialInjury) : SharedRemedies.Injury :=
  {e.injury with
    aggrievedByRecklessDisregard := e.agencyPublishedProcedure && e.officerOrEmployee &&
      e.recklessActionOrOmission && e.aggrievedByIt
    justifiedHigherHourly := e.injury.justifiedHigherHourly.filter fun _ => e.courtCostOfLivingOrSpecialFactor}
def damagesRows (src category : String) (e : OfficialInjury) : Plan Effect :=
  let injury := measuredLoss e
  let m := SharedRemedies.damages injury
  let checked := (SharedRemedies.recklessCase injury).toOption.isSome
  let liable := checked && m.entitled
  let net := injury.monetaryLoss - injury.negligenceReduction
  let penalty := m.maySue && injury.frivolousFinding
  ⟨src,[
    [clause m.maySue False (.instruction "May sue the State of California for damages in superior court."),
     clause (!checked) False (.review "Verify the proceeding, direct losses, reductions and enhanced rate.")],
    [clause liable False (fraction60 m.maximum60)],
    [clause liable False (.cents injury.monetaryLoss)],
    [clause liable False (fraction60 (m.maximum60 - 60*net))],
    [clause liable False (.cents injury.reasonableCourtCosts)],
    directRow liable "Apply prevailing market rates for services of this kind and quality.",
    [clause liable False (fraction60 m.expertCost60)],
    [clause (liable && injury.studyNecessary) False (.cents injury.reasonableStudy)],
    [clause liable False (fraction60 m.lawyerCost60)],
    [clause liable False (.instruction "Consider plaintiff's contributing negligence or omissions."),
     clause liable False (.cents net)],
    [clause penalty False (.instruction "Court may penalize a frivolous position up to $10,000."),
     clause (penalty && e.penaltyOrderedCents.any (· ≤ 1000000)) False
       (.instruction ("Pay on agency notice and demand. Collect as a " ++ category ++ " under this part.")),
     clause (penalty && e.penaltyOrderedCents.any (· > 1000000)) False (.review "Ordered penalty exceeds the limit.")]]⟩
def recklessExample : OfficialInjury := ⟨true,true,true,true,false,SharedRemedies.counsel true true,none⟩
theorem lawyer_increase_needs_court_factor (e : OfficialInjury) (w : SharedRemedies.WorkMinutes)
    (h : e.courtCostOfLivingOrSpecialFactor = false) :
    SharedRemedies.reasonable60 (SharedRemedies.lawyerCap (measuredLoss e)) w ≤ 7500*w.minutes := by
  apply SharedRemedies.no_increase_without_justification
  cases c : e.injury.justifiedHigherHourly <;> simp [measuredLoss,c,h,Option.filter]

end TaxLaw.StateProcedureLaw

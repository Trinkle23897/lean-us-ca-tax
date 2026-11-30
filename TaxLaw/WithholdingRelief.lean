import TaxLaw.ContinuousWithholding

namespace TaxLaw.HouseholdCreditsLaw
open Lean
open California (Date)
open TaxLaw.CodeConstructionLaw (clause Plan readPlan Judgments sentence)
open TaxLaw.ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- RTC §18673 concerns an earnings order under Article 4. The employer's
-- assessment and the later posting to the taxpayer's account are separate events.
structure MissingEarnings where
  chapter5Article4 : Bool
  excludedArticle5Or55Or6Or10878 : Bool
  evidenceFurnishedByTaxpayer : Bool
  firstWithholding : Date
  determination : Date
  unremittedCentsAtDetermination : Nat
  remainingCents : Nat
  noticeMailedToLastAddress : Option Date
  assessedOn : Option Date
  finalAndPayableCents : Option Nat
  accountCredited : Bool
  revisedOrWithdrawnAndTaxpayerNotified : Bool
  asOf : Date
  deriving Repr, ToJson, FromJson

def employerGrace (e : MissingEarnings) :=
  e.noticeMailedToLastAddress.map (California.Statute.plusDays 15)

def assessmentLimit (e : MissingEarnings) := ISO.afterMonths e.firstWithholding 84

def supportedEarnings (e : MissingEarnings) :=
  let known := fun (d : Date) => d.valid && d.stamp ≤ e.asOf.stamp
  e.asOf.valid && known e.firstWithholding && known e.determination &&
  e.firstWithholding.stamp ≤ e.determination.stamp && (assessmentLimit e).valid &&
  e.noticeMailedToLastAddress.all (fun d => known d && e.determination.stamp ≤ d.stamp) &&
  e.assessedOn.all (fun d => known d && d.stamp < (assessmentLimit e).stamp &&
    (employerGrace e).any (fun untilDate => untilDate.stamp < d.stamp)) &&
  e.remainingCents ≤ e.unremittedCentsAtDetermination &&
  (e.finalAndPayableCents.isNone || e.assessedOn.isSome) &&
  (!e.accountCredited || e.finalAndPayableCents.isSome)

def employerOwes (e : MissingEarnings) :=
  supportedEarnings e && e.chapter5Article4 && !e.excludedArticle5Or55Or6Or10878 &&
  e.evidenceFurnishedByTaxpayer && e.determination.stamp ≥ 19991010 &&
  e.unremittedCentsAtDetermination > 0

def canAssessEmployer (e : MissingEarnings) :=
  employerOwes e && e.remainingCents > 0 && e.assessedOn.isNone &&
  (employerGrace e).any (fun d => d.stamp < e.asOf.stamp) &&
  e.asOf.stamp < (assessmentLimit e).stamp

def employeeStay (e : MissingEarnings) :=
  employerOwes e && !e.accountCredited && !e.revisedOrWithdrawnAndTaxpayerNotified

def wageRelief (e : MissingEarnings) : Plan AuditOutcome :=
  let liable := employerOwes e
  let finalDue := liable && e.finalAndPayableCents.isSome
  let stayed := employeeStay e
  ⟨"18673",[
    [clause (¬supportedEarnings e) False .dateOrTimeFactsNeeded,
     clause liable False (.cents e.unremittedCentsAtDetermination)],
    [clause liable False (.instruct "Mail the employer at its last known address."),
     clause liable False (.deadline (employerGrace e))],
    [clause liable False (.check (canAssessEmployer e)),
     clause liable False (.deadline (some (assessmentLimit e))),
     clause (canAssessEmployer e) False (.instruct "Assess and collect as a deficiency. Interest begins at first withholding.")],
    [clause finalDue False (.cents (e.finalAndPayableCents.getD 0)),
     clause finalDue False (.instruct "Credit the assessed amount immediately, effective on the first withholding date.")],
    [clause stayed False (.instruct "Stay collection against the taxpayer.")],
    [clause stayed False (.cents e.unremittedCentsAtDetermination)],
    [clause liable False (.check stayed)],
    [clause (finalDue ∧ e.accountCredited) False (.instruct "Exclusive remedy against the employer for this amount.")],
    [clause e.excludedArticle5Or55Or6Or10878 False (.instruct "This statutory remedy does not apply.")],
    [clause e.determination.valid False (.check (decide (e.determination.stamp ≥ 19991010)))]]⟩

theorem stay_ends_at_posting (e : MissingEarnings) (posted : e.accountCredited) :
    employeeStay e = false := by simp [employeeStay,posted]

def payrollNotice (posted : Bool) : MissingEarnings :=
  ⟨true,false,true,⟨2025,1,28⟩,⟨2025,2,3⟩,41200,41200,some ⟨2025,2,4⟩,
    some ⟨2025,3,17⟩,some 41200,posted,false,⟨2025,7,17⟩⟩

theorem due_before_posting :
    employeeStay (payrollNotice false) ∧ ¬employeeStay (payrollNotice true) := by decide +kernel

structure AgentEvidence where
  requiredUnderArticle : Bool
  paidFTB : Bool
  refundedToWithholder : Bool
  bankDepositSubjectToNotice : Bool
  jointOrThirdPartyNoDebtorInterest : Bool
  namedOnAccount : Bool
  currentAddressAvailable : Bool
  personReceivedNotice : Bool
  reasonableServiceChargeCents : Nat
  bonaFideFederalPriorityDispute : Bool
  deriving Repr, ToJson, FromJson

def mailHolder (a : AgentEvidence) :=
  a.requiredUnderArticle && a.bankDepositSubjectToNotice && a.namedOnAccount && a.currentAddressAvailable

def holderCharge (a : AgentEvidence) :=
  if mailHolder a && a.personReceivedNotice then min 300 a.reasonableServiceChargeCents else 0

def payorProtection (a : AgentEvidence) : Plan AuditOutcome :=
  let underOrder := a.requiredUnderArticle
  let paid := underOrder && a.paidFTB
  ⟨"18674",[
    [clause underOrder False (.instruct "Comply without resorting to court action."),
     clause paid a.refundedToWithholder (.instruct "No liability to the person from whom withheld for this payment."),
     clause (paid ∧ a.bankDepositSubjectToNotice ∧ a.jointOrThirdPartyNoDebtorInterest)
       a.refundedToWithholder (.instruct "No liability for this payment to any holder of an interest in the account.")],
    [clause (mailHolder a) False (.instruct "Send first-class notice of the reason, amount and remittance date."),
     clause (mailHolder a) False (.cents (holderCharge a))],
    [clause (underOrder ∧ a.bonaFideFederalPriorityDispute) False (.instruct "Interpleader permitted.")]]⟩

theorem capped_per_notice_recipient (a : AgentEvidence) :
    holderCharge a ≤ 300 ∧ (¬a.personReceivedNotice → holderCharge a = 0) := by
  unfold holderCharge
  split <;> simp_all [Nat.min_le_left]

inductive WithholdOrder where
  | personalProperty (order : PropertyOrder) (asset : AssetOrder)
  | electronicBank (order : PropertyOrder)
  | successivePayments (levy : ContinuingLevy)
  | unremittedAmount (employerOrPerson noticeServedUnder18670Or18671 : Bool)
      (failureAmountAfterSpecialLimitsCents : Nat)
  | missingEmployer (evidence : MissingEarnings)
  | agentRemittance (agent : AgentEvidence)
  deriving Repr, ToJson, FromJson

def levyPlan : WithholdOrder → Plan AuditOutcome
  | .personalProperty p h => propertyRows p h
  | .electronicBank p => electronicRows p
  | .successivePayments l => continuingRows l
  | .unremittedAmount employer served amount =>
    sentence "18672" (clause (employer ∧ served ∧ amount > 0) False (.cents amount))
  | .missingEmployer e => wageRelief e
  | .agentRemittance a => payorProtection a

abbrev levyNoticeRule := readPlan levyPlan
theorem levyNotice_cases (k : String) (x : WithholdOrder) (v : Judgments AuditOutcome) :
    resolve (levyNoticeRule k) x = some v ↔ permits (levyNoticeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.HouseholdCreditsLaw

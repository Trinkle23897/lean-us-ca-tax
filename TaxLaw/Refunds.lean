import TaxLaw.Redetermination
namespace TaxLaw.Procedure
open California Lean

-- Administrative claims, enforcement, civil action and erroneous
-- overpayments. Identifiers of cross-referenced provisions differ
-- from part to part. The actor below is always as in the pinned text.
structure Disability where
  aliveAndUnableToManageAffairs : Bool
  medicallyDeterminableWithPrescribedProof : Bool
  mayResultInDeath : Bool
  actualOrExpectedContinuousMonths : Nat
  representativeAuthorizedNow : Bool
  claimAlreadyBarredWhenLawTookEffect : Bool

def impaired (x : Disability) :=
  x.aliveAndUnableToManageAffairs && x.medicallyDeterminableWithPrescribedProof &&
    (x.mayResultInDeath || x.actualOrExpectedContinuousMonths ≥ 12)

def disablingException (x : Disability) :=
  x.representativeAuthorizedNow || x.claimAlreadyBarredWhenLawTookEffect

-- Query for each period. No restriction on the onset date.
def suspend (sectionRef : String) : Rule Disability (String × Bool) :=
  ⟨impaired, disablingException,fun _ => (sectionRef,true), fun _ => (sectionRef,false)⟩

theorem agent_prevents_toll (x : Disability) (s : String) (h : x.representativeAuthorizedNow) :
    (branch (suspend s) x).2 = false := by simp [branch,suspend,disablingException,h]

structure Enforcement where
  taxPenaltyOrInterestOverpaidByLevyLienOrOtherEnforcement : Bool
  overpaidDay : Date
  claimDay : Date

def enforcementRefund (supersedes : String) : Rule Enforcement String :=
  whenTrue (fun p => p.taxPenaltyOrInterestOverpaidByLevyLienOrOtherEnforcement &&
    withinMonths p.overpaidDay 36 p.claimDay) (fun _ => "Must approve notwithstanding §" ++ supersedes)

structure PartialClaim where
  onOrAfterRelevantEffectiveDate : Bool
  otherwiseValidUnder : List String
  articleStartingAt : String
  singleDeterminationTaxInterestOrPenaltyNotFullyPaid : Bool
  laterPaymentToSameDetermination : Bool

def laterPaid (validity articles : List String) : Rule PartialClaim Bool :=
  whenTrue (fun p => p.onOrAfterRelevantEffectiveDate &&
    p.singleDeterminationTaxInterestOrPenaltyNotFullyPaid && articles.contains p.articleStartingAt &&
    validity.all p.otherwiseValidUnder.contains) (·.laterPaymentToSameDetermination)

structure Overpaid where
  foundIntentionalOrCareless : Bool
  filedAndRequestsDeferral : Bool
  requestedDays : Nat

structure InterestRight where
  denyAllInterest : Bool
  mayConditionDeferralOnInterestWaiver : Option Nat

def overpayment : Rule Overpaid InterestRight :=
  all (fun p => ⟨p.foundIntentionalOrCareless,
    if p.filedAndRequestsDeferral then some p.requestedDays else none⟩)

def earlier (a : Date) (b : Option Date) :=
  match b with | some d => if d.stamp < a.stamp then d else a | none => a

inductive Settlement where
  | credit (endAccrualOnUnderlying : Date)
  | refund (approved : Date) (toldCouldFileBeforeClaim : Option Date)

def following (d : Date) (day : Nat) := months {d with day} 1
def endInterest (day : Nat) : Settlement → Date
  | .credit endOn => endOn
  | .refund approved notice => following (earlier approved notice) day

structure Accrual where
  fromDate : Date
  toDate : Date
  applyModifiedMonthly6591point5 : Bool
  refundOrCreditInterestPreviouslyImposed : Bool

def refundAccrual (start stop : Nat) : Rule (Date × Settlement) Accrual :=
  all (fun t => ⟨following t.1 start,endInterest stop t.2,true,true⟩)

structure ErrorRelief where
  officialEmployeeUnreasonableErrorOrDelayContributed : Bool
  significantAspectFromTaxpayer : Bool
  prescribedDeclarationUnderPenaltyOfPerjuryAndOtherInformation : Bool
  taxPeriodBegins : Date
  interestCharged : Nat

def delayInterest : Rule ErrorRelief Nat :=
  -- Upper bound of a discretionary reduction, with required filing.
  whenTrue (fun e => e.officialEmployeeUnreasonableErrorOrDelayContributed &&
    !e.significantAspectFromTaxpayer && e.taxPeriodBegins.stamp ≥ 20000101 &&
    e.prescribedDeclarationUnderPenaltyOfPerjuryAndOtherInformation)
    (fun e => e.interestCharged)

-- Distinguish prohibition, lack of authority, permission and duty.
def noClaimNoAction : Rule Bool Bool :=
  all (fun dulyFiledForRefundOrCredit => !dulyFiledForRefundOrCredit)
def lostDemands : Rule Bool Bool :=
  all (fun filedInTimeAsSpecifiedByThisArticle => !filedInTimeAsSpecifiedByThisArticle)
def noAssigneeJudgment : Rule (Bool × Bool) Bool :=
  all (fun t => t.1 || !t.2) -- by/in name of assignee, by actual payer

structure Recourse where
  filedClaim : Date
  actionDate : Date
  mailed : Option Date
  limitedToClaimGrounds : Bool
  competentSacramentoCourt : Bool
  overpaymentClaimed : Nat
  disallowed : Nat
  recoverySought : Nat

def inaction (p : Recourse) :=
  (months p.filedClaim 6).stamp < p.actionDate.stamp &&
    !p.mailed.any (fun d => d.stamp ≤ p.actionDate.stamp)

def afterMail (p : Recourse) :=
  p.mailed.any (fun d => withinDays (Home.ordinal d) 90 (Home.ordinal p.actionDate))

def rightToSue (p : Recourse) (beforeMail : Bool) :=
  p.limitedToClaimGrounds && p.recoverySought > 0 &&
  if beforeMail then inaction p && p.recoverySought ≤ p.overpaymentClaimed
  else afterMail p && p.competentSacramentoCourt && p.recoverySought ≤ p.disallowed

def deemedDenied : Rule Recourse Bool := all (fun p => rightToSue p true)
def afterDenial : Rule Recourse Bool := all (fun p => rightToSue p false)

theorem mailing_closes_deemed (p : Recourse) (d : Date) (m : p.mailed = some d)
    (gone : d.stamp ≤ p.actionDate.stamp) : rightToSue p true = false := by
  simp [rightToSue,inaction,m,gone]

def disallowedNotice (service : String) : Rule Nat (Nat × String) :=
  -- Serve notice by specified code method even on partial denial.
  all (fun day => (day + 30,service))

structure Judgment where
  forPlaintiff : Bool
  amount : Nat
  due : Nat
  dueAndPayable : Nat

def partsOfAward (payableOnly : Bool) (j : Judgment) :=
  let credit := min j.amount (if payableOnly then j.dueAndPayable else j.due)
  (credit,j.amount-credit)

def award (payableOnly : Bool) : Rule Judgment (Nat × Nat) :=
  whenTrue (·.forPlaintiff) (partsOfAward payableOnly)

theorem judgment_conservation (b : Bool) (j : Judgment) :
    (partsOfAward b j).1+(partsOfAward b j).2 = j.amount := by simp only [partsOfAward]; omega

structure JudgmentInterest where
  illegallyCollected : Nat
  paymentDay : Nat
  creditAllowanceDay : Option Nat
  warrantDay : Option Nat
  selectedDay : Nat

def judgmentStops (j : JudgmentInterest) :=
  j.selectedDay ≥ j.paymentDay && (j.creditAllowanceDay == some j.selectedDay ||
    j.warrantDay.any (fun d => j.selectedDay < d && d ≤ j.selectedDay+30))

def judgmentInterest : Rule JudgmentInterest (Nat × Nat × Nat × String) :=
  whenTrue judgmentStops (fun j =>
    (j.illegallyCollected,j.paymentDay,j.selectedDay,"Modified annual §6591.5 rate"))

structure WrongPayment where
  erroneousRefundOrCredit : Nat
  warrantOrCreditDate : Date
  proposedDeficiencyDate : Date
  fraud : Bool

structure Recovery where
  controllerRatherThanCollectingBoardSues : Bool
  maySueInPeoplesNameInCompetentSacramentoCourt : Nat
  alternativeAgencyRecovery : Nat
  permittedDeficiencyArticles : List String
  withoutFraudLastDeficiencyDate : Date

def recovery (controller : Bool) (articles : List String) : Rule WrongPayment Recovery :=
  whenTrue (fun w => w.erroneousRefundOrCredit > 0) (fun w =>
    let eligible := w.fraud || withinMonths w.warrantOrCreditDate 36 w.proposedDeficiencyDate
    ⟨controller,w.erroneousRefundOrCredit,w.erroneousRefundOrCredit,if eligible then articles else [],
      months w.warrantOrCreditDate 36⟩)

structure Grace where
  actionUnder : String
  actionDate : Date
  foundNoCausationByPayerOrRelatedApartFromFilingClaim : Bool
  noticeServedDay : Option Nat

-- None while unserved. Some k bars interest until k.
def refundGrace (sectionRef : String) (earliest : Nat) : Rule Grace (Option Nat) :=
  whenTrue (fun g => g.actionUnder == sectionRef && g.actionDate.stamp ≥ earliest &&
    g.foundNoCausationByPayerOrRelatedApartFromFilingClaim) (fun g => g.noticeServedDay.map (·+30))

def venue (actionRef : String) : Rule (String × Bool) Bool :=
  -- True means authority for court to change trial place with AG consent.
  whenTrue (fun p => p.1 == actionRef) (·.2)

def litigationDuties : List String :=
  ["Attorney General shall prosecute","Code of Civil Procedure governs service of summons, pleadings, proof, trials and appeals"]

def litigate (actionRef : String) : Rule String (List String) :=
  whenTrue (fun action => actionRef.isEmpty || action == actionRef) (fun _ => litigationDuties)

structure Invalidation where
  illegalDeterminationByFilerOrAgency : Bool
  identifiedParty : String
  determinedCents : Nat
  dueCents : Nat
  amountOfCancellationDeterminationCents : Nat

structure Cancellation where
  recordAndAuthorizeCancellation : Bool
  certifyAgainst : String
  certifiedExcessCents : Nat
  minimumPublicDaysAfterEffective : Nat

def cancelIllegal : Rule Invalidation Cancellation :=
  whenTrue (·.illegalDeterminationByFilerOrAgency) (fun x =>
    ⟨true,x.identifiedParty,x.determinedCents-x.dueCents,
      if x.amountOfCancellationDeterminationCents > 5000000 then 10 else 0⟩)

theorem exact_disclosure (x : Invalidation) :
    (branch cancelIllegal x).minimumPublicDaysAfterEffective = 10 ↔
      x.amountOfCancellationDeterminationCents > 5000000 := by
  simp [branch,cancelIllegal,whenTrue]

structure BankError where
  directReasonableLevyNoticeProcessingCollectionCharge : Bool
  paidNotWaivedOrReimbursed : Nat
  incurred : Nat
  prescribedClaimFiled : Nat
  prescribedClaimReceived : Nat
  boardFindsOwnError : Bool
  respondedFullyBeforeError : Bool
  reasonableCauseWaiverGranted : Bool

structure Response where
  permittedMaximum : Nat
  mustRespondBy : Nat
  writtenReasonsIfDenied : Bool

def bankBill (x : BankError) : Response :=
  let pass := x.directReasonableLevyNoticeProcessingCollectionCharge && x.boardFindsOwnError &&
    (x.respondedFullyBeforeError || x.reasonableCauseWaiverGranted) &&
    withinDays x.incurred 90 x.prescribedClaimFiled
  ⟨if pass then x.paidNotWaivedOrReimbursed else 0,x.prescribedClaimReceived+30,true⟩

def bankRefund := all bankBill

theorem waiver_is_limited (x : BankError) (err : x.boardFindsOwnError = false) :
    (bankBill {x with reasonableCauseWaiverGranted := true}).permittedMaximum = 0 ∧
      (bankBill x).mustRespondBy = x.prescribedClaimReceived+30 := by simp [bankBill,err]

structure HearingExpense where
  claim : Date
  decisionFinal : Date
  agencyFindsUnreasonableAfterConsideringSubstantialJustification : Bool
  afterNoticeOrRefundClaimForUnreasonableIssuesOnly : Nat
  specifiedReasonableAward : Option Nat

def canReimburse (h : HearingExpense) :=
  h.claim.stamp ≥ 20000101 && withinMonths h.decisionFinal 12 h.claim &&
    h.agencyFindsUnreasonableAfterConsideringSubstantialJustification &&
    h.specifiedReasonableAward.any (fun a => a ≤ h.afterNoticeOrRefundClaimForUnreasonableIssuesOnly)

def expenses : Rule HearingExpense (Nat × Nat) :=
  -- Entitlement given actual award, public-record minimum BEFORE
  -- effective date for proposed awards, regardless of amount.
  all (fun h => (if canReimburse h then h.specifiedReasonableAward.getD 0 else 0,10))

end TaxLaw.Procedure

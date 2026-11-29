import TaxLaw.Refunds
namespace TaxLaw.Procedure
open California Lean

def quarterEnd (d : Date) := monthEndAfter {d with month := 3*d.quarter} 0

-- §6902. Annual period end or quarterly period for which the
-- overpayment was made, distinct from the actual payment date.
structure LimitInput where
  annualPeriodEnding : Option Date
  dayInQuarter : Date
  paid : Date
  coveredDeterminationFinal : Option Date
  waiver6488EndsExclusive : Option Date
  properClaimFiled : Option Date
  approvalDay : Date
  isCredit : Bool
  deriving Repr, ToJson, FromJson

def threeYears (r : LimitInput) :=
  months (monthEndAfter (r.annualPeriodEnding.getD (quarterEnd r.dayInQuarter)) 1) 36

def normalEnd (r : LimitInput) :=
  later (later (threeYears r) (some (months r.paid 6))) (r.coveredDeterminationFinal.map (months · 6))

def waiverAllows (r : LimitInput) : Bool :=
  r.waiver6488EndsExclusive.any fun w =>
    r.isCredit || r.properClaimFiled.any (fun f => f.stamp < w.stamp && f.stamp ≤ r.approvalDay.stamp)

def timePreserved (r : LimitInput) :=
  r.approvalDay.stamp ≤ (normalEnd r).stamp ||
    r.properClaimFiled.any (fun f => f.stamp ≤ (normalEnd r).stamp && f.stamp ≤ r.approvalDay.stamp)

def normalLimit : Rule LimitInput Bool :=
  overridden waiverAllows timePreserved (fun _ => true)

theorem at_least_both (r : LimitInput) :
    (months r.paid 6).stamp ≤ (normalEnd r).stamp ∧
    (threeYears r).stamp ≤ (normalEnd r).stamp ∧
      (∀ d, r.coveredDeterminationFinal = some d → (months d 6).stamp ≤ (normalEnd r).stamp) := by
  unfold normalEnd later; cases h : r.coveredDeterminationFinal <;>
    simp only [Option.map_none,Option.map_some] <;> grind

structure ClassClaim where
  writtenSpecificGrounds : Bool
  forClass : Bool
  -- One pair per member: authorization in writing, and signature
  -- by that member or a duly authorized representative.
  signatures : List (Bool × Bool)

def validClass (c : ClassClaim) := c.writtenSpecificGrounds &&
  (!c.forClass || (!c.signatures.isEmpty && c.signatures.all (fun p => p.1 && p.2)))

def classFiling := all validClass

theorem no_collective_signature (p : ClassClaim) (h : p.forClass) (ok : validClass p)
    (x : Bool × Bool) (belongs : x ∈ p.signatures) : x.1 ∧ x.2 := by
  simp only [validClass,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at ok
  exact ok.2.2 x belongs

inductive Reason where
  | taxInterestOrPenaltyNotDue | unnecessary6480Prepayment | settlement7093point5 | noneOfThese
  deriving DecidableEq

structure RecordedRefund where
  foundDuplicateErroneousOrIllegalPaymentCollectionOrComputation : Bool
  certifiedParty : String
  excessCents : Nat
  currentlyPayableHere : Nat
  agencyDetermination : Reason
  amountDeterminedCents : Nat

inductive Process where
  | recordAndCertifyOnly (toPerson : String) (excess publicDays : Nat)
  | certifyCreditRefundToPayerOrSuccessor (toPerson : String) (credit refund publicDays : Nat)
  | creditOrRefundPurchaser (overpaid publicDays : Nat)

def publicAfter (amount : Nat) := if amount > 5000000 then 10 else 0

inductive Repayment where
  | agency (r : RecordedRefund)
  | purchaser (requiredToCollectWith6201Receipt : Bool) (useOverpaid amountDeterminedCents : Nat)

def repay : Repayment → Process
  | .purchaser _ value amount => .creditOrRefundPurchaser value (publicAfter amount)
  | .agency a =>
    let days := publicAfter a.amountDeterminedCents
    if a.agencyDetermination == .noneOfThese then .recordAndCertifyOnly a.certifiedParty a.excessCents days
    else .certifyCreditRefundToPayerOrSuccessor a.certifiedParty
      (min a.excessCents a.currentlyPayableHere) (a.excessCents-a.currentlyPayableHere) days

def dutyToRepay : Rule Repayment Process :=
  whenTrue (fun
    | .agency a => a.foundDuplicateErroneousOrIllegalPaymentCollectionOrComputation
    | .purchaser properReceipt _ _ => properReceipt) repay

structure RetailError where
  actuallyPaidExcessRepresentedAsReimbursement : Nat
  notifiedByAgencyOrCustomer : Bool
  refusesOrFailsToReturnMistakenOrKnowingExcess : Bool
  remittedToState : Nat
  sameTransactionDueAndPayable : Nat

structure Disposition where
  mustReturnToCustomer : Nat
  mustRemitInstead : Nat
  creditedOnSameTransaction : Nat
  balanceObligationToState : Nat

def returnExcess (r : RetailError) : Disposition :=
  let n := r.actuallyPaidExcessRepresentedAsReimbursement
  if r.refusesOrFailsToReturnMistakenOrKnowingExcess then
    let paid := min n r.remittedToState
    ⟨0,n,min paid r.sameTransactionDueAndPayable,paid-r.sameTransactionDueAndPayable⟩
  else ⟨n,0,0,0⟩

def reimbursement := whenTrue RetailError.notifiedByAgencyOrCustomer returnExcess

structure Vendor where
  paidUseUnderCh3 : Bool
  restsOn6401 : Bool
  determinationUnder6481or6511 : Bool
  vendorRemittanceProved : Bool

def barVendorClaim : Rule Vendor Bool :=
  whenTrue (fun v => v.paidUseUnderCh3 && v.restsOn6401)
    (fun v => !v.determinationUnder6481or6511 && !v.vendorRemittanceProved)

-- §6902.1 historical exception only. No new 2025 filing.
structure MobileRefund where
  proofAcceptedUsedSoldThroughDealerNotForOwnAccount : Bool
  registrationTransferred : Date
  overpaidOnNonVehicleItemsUnder6012and6276 : Nat
  claimed : Date

def mobile : Rule MobileRefund Nat :=
  whenTrue (fun m => m.proofAcceptedUsedSoldThroughDealerNotForOwnAccount &&
    m.registrationTransferred.stamp ≥ 19770101 && m.registrationTransferred.stamp < 19800101 &&
    m.claimed.stamp ≤ 19821231) (·.overpaidOnNonVehicleItemsUnder6012and6276)

def injunction : Rule (Bool × Bool) Bool :=
  -- Legal or equitable process against the state or covered
  -- official, seeking to prevent or restrain covered collection.
  all (fun t => t.1 && t.2)

structure CitySuit where
  validArticleOneClaim : Bool
  agOfficeInCaliforniaCityOrCityCountyCompetentCourt : Bool
  facts : Recourse
  anyTimelyProceeding : Bool

def cityAction : Rule CitySuit (Bool × Bool) :=
  whenTrue (·.validArticleOneClaim) (fun s =>
    let allowed := rightToSue {s.facts with
      competentSacramentoCourt := s.agOfficeInCaliforniaCityOrCityCountyCompetentCourt} false
    let passed := s.facts.mailed.any (fun d => Home.ordinal d+90 < Home.ordinal s.facts.actionDate)
    (allowed,passed && !s.anyTimelyProceeding))

def trialPlace : Rule (Bool × Bool) String :=
  all (fun t => if t.1 && t.2 then "As changed by court with AG consent" else "Sacramento County")

def recoverSales : Rule (WrongPayment × Date) Recovery :=
  whenTrue (fun t => t.1.erroneousRefundOrCredit > 0) (fun t =>
    let endMonth := monthEndAfter (quarterEnd t.2) 1
    let base := {t.1 with warrantOrCreditDate := endMonth}
    -- This is an upper deadline, not a minimum waiting period.
    let r := branch (recovery true ["6481","6536"]) base
    {r with permittedDeficiencyArticles :=
      if base.fraud || base.proposedDeficiencyDate.stamp ≤ r.withoutFraudLastDeficiencyDate.stamp
      then ["6481","6536"] else []})

-- A verified individual refund claim. No other special periods,
-- litigation, partial payments or disability in this comparison.
structure SalesClaim where
  dates : LimitInput
  enforced : Bool
  excessCertifiedCents : Nat
  amountsDueCents : Nat
  deriving Repr, ToJson, FromJson

structure SalesReply where
  ordinaryEnd : Date
  compulsoryCollectionRuleUntil : Option Date
  fitsOrdinaryOrWaiver : Bool
  mustApproveUnder6902point3 : Bool
  creditRefundIfApproved : Option (Nat × Nat)
  deriving Repr, DecidableEq, ToJson

def reply (p : SalesClaim) : SalesReply :=
  let dates := p.dates
  let ok := branch normalLimit dates
  let forced := p.enforced && !dates.isCredit
  let extra := dates.properClaimFiled.any fun d =>
    d.stamp ≤ dates.approvalDay.stamp && (enforcementRefund "6902").trigger ⟨forced,dates.paid,d⟩
  let pair := if ok || extra then
    some (min p.excessCertifiedCents p.amountsDueCents,p.excessCertifiedCents - p.amountsDueCents) else none
  ⟨normalEnd dates,if forced then some (months dates.paid 36) else none,ok,extra,pair⟩

def refund (p : SalesClaim) : Except String SalesReply := do
  let x := p.dates
  if x.isCredit || !x.paid.valid || !x.dayInQuarter.valid || !x.approvalDay.valid2025 ||
      [x.annualPeriodEnding,x.coveredDeterminationFinal,x.waiver6488EndsExclusive].any
        (fun o => o.any (fun d => !d.valid)) ||
      !x.properClaimFiled.any (fun d => d.valid && x.paid.stamp ≤ d.stamp && d.stamp ≤ x.approvalDay.stamp) then
    throw "Individual refund scenario requires a valid prior written claim, actual overpayment and 2025 decision"
  return reply p

def compelled (yes : Bool) : SalesClaim :=
  ⟨⟨none,⟨2019,12,31⟩,⟨2023,8,31⟩,none,none,
      some ⟨2025,8,7⟩,⟨2025,9,1⟩,false⟩,yes,8000000,1300000⟩

theorem enforcement_matters :
    (reply (compelled false)).creditRefundIfApproved = none ∧
    (reply (compelled true)).ordinaryEnd = ⟨2024,2,29⟩ ∧
    (reply (compelled true)).creditRefundIfApproved = some (1300000,6700000) := by decide +kernel

end TaxLaw.Procedure

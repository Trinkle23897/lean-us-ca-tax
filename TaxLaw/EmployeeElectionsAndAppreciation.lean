import TaxLaw.QualifiedPlanRolloverBases
import TaxLaw.PlanStockAppreciation
import TaxLaw.DifferentCatchUpLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California RetirementLaw

structure PremiumsAfterSafetyService where
  eligibleOfficerAndGovernmentPlan : Bool := false
  properElection : Bool := false
  directToInsurer : Bool := false
  attested : Bool := false
  premiums : Nat := 0
  distributionsForPremiums : Nat := 0
  aggregateTaxableValue : Nat := 0
  deriving Repr, FromJson, ToJson

def officerHealthExclusion (p : PremiumsAfterSafetyService) :=
  if p.eligibleOfficerAndGovernmentPlan && p.properElection &&
    (p.directToInsurer || (p.attested && p.distributionsForPremiums ≤ p.premiums)) then
    min 3000 (min p.premiums (min p.distributionsForPremiums p.aggregateTaxableValue)) else 0

structure DeferralsAcrossEmployers where
  cashOrDeferred : Nat := 0
  sarSep : Nat := 0
  salary403b : Nat := 0
  oneTimeIrrevocable : Nat := 0
  simple : Nat := 0
  designatedRothInTotal : Nat := 0
  qualifiedLongServiceEmployer : Bool := false
  creditedServiceMonths : Nat := 0
  employerPriorDeferrals : Nat := 0
  pastLongService : Nat := 0
  pastLongServiceRoth : Nat := 0
  eligibleCatchUp : Nat := 0
  noticeAcceptedOnTime : Bool := false
  repayment : Option Date := none
  returnableEarnings : Nat := 0
  paidIncludingEarnings : Nat := 0
  deriving Repr, FromJson, ToJson

def longService403b (q : DeferralsAcrossEmployers) :=
  if q.qualifiedLongServiceEmployer && q.creditedServiceMonths ≥ 180 then
    min (q.salary403b-q.oneTimeIrrevocable) (min 3000
      (min (15000-q.pastLongService-q.pastLongServiceRoth)
        (5000*q.creditedServiceMonths/12-q.employerPriorDeferrals))) else 0

def allDeferrals (q : DeferralsAcrossEmployers) :=
  q.cashOrDeferred+q.sarSep+(q.salary403b-q.oneTimeIrrevocable)+q.simple

def deferralExcess (q : DeferralsAcrossEmployers) :=
  allDeferrals q - (23500+longService403b q+q.eligibleCatchUp)

structure EmployeeTaxChoices where
  trust : FromEmployeeTrust
  nraFederalTotalBasicPay : Nat := 0
  nraForeignExemptPay : Nat := 0
  stock : Distribution × Securities
  stockMarketValue : Nat
  deferrals : DeferralsAcrossEmployers := {}
  sepPaid : Nat := 0
  sepPay : Nat := 0
  rothSEP : Bool := false
  hceDisparity : Nat := 0
  directStockExchange : Bool := false
  daysToReacquire : Option Nat := none
  extendedByService : Nat := 0
  cashDistributionDuringGap : Bool := false
  officer : PremiumsAfterSafetyService := {}
  deriving Repr, FromJson, ToJson

def stockAndRecipientRows (x : EmployeeTaxChoices) : List Finding :=
  let rule := instructionIf true
  let foreign := x.nraFederalTotalBasicPay > 0
  let payNet := x.nraFederalTotalBasicPay-x.nraForeignExemptPay
  let d := x.stock.1
  let f := x.stock.2
  let whole := (lump d).getD false
  let exclusion := excludedNUA x.stock
  let notice := instructionIf (candidateForTransfer x.trust.toPlan > 0)
  [rule "Treat spouse or former-spouse alternate payee as distributee under a qualified domestic relations order.",
   rule "Use the spouse's rollover election as for the employee.",
   shareIf foreign (x.trust.taxableDistributed72*payNet) x.nraFederalTotalBasicPay,
   amountIf foreign payNet,
   amountIf foreign x.nraFederalTotalBasicPay,
   rule "Use the civil service definition of basic pay.",
   rule "Do not accelerate traditional cash-or-deferred contributions merely because cash was available.",
   optionalAmount (if !whole then exclusion else none),
   optionalAmount (if whole then exclusion else none) ++ instructionIf whole "Allow return election to include otherwise excluded appreciation.",
   optionalAmount (exclusion.map (x.stockMarketValue-·)) ++ instructionIf true "Determine unrealized appreciation and basis under regulations.",
   rule "Apply the lump-sum rules.",
   instructionIf whole "Require distribution of the full statutory balance in one recipient taxable year.",
   rule "Permit payment because of death.",
   rule "Permit payment after age 59½.",
   rule "Permit severance of an ordinary employee.",
   rule "Permit disability of a self-employed worker.",
   rule "Require qualified trust or section 403(a) plan. Combine multiple trust recipients and omit accumulated deductible employee contributions.",
   optionalAmount (planBalance d.group),
   rule "Combine trusts under the same plan and employer plans by pension, profit-sharing and stock-bonus class.",
   rule "Exclude nonqualified trusts and nonconforming annuity contracts.",
   rule "Disregard community property.",
   instructionIf d.portionSubjectTo72m5A "Remove the portion subject to section 72(m)(5).",
   rule "Subtract amounts payable to alternate QDRO payees.",
   rule "Subtract defined contribution amounts transferred to qualified defined benefit cost-of-living arrangements.",
   rule "Count full alternate balances of spouse or former spouse separately if the employee payment would qualify.",
   instructionIf (issuedSecurity f) "Require employer securities.",
   rule "Include corporate shares, registered or coupon bonds and debentures.",
   rule "Include parent and subsidiary issuers under section 424.",
   instructionIf false "Repealed.",
   amountIf x.trust.toPlan.move.direct (taxDeferredOnTransfer x.trust.toPlan),
   notice "Give the recipient a written explanation reasonably before payment.",
   notice "Explain direct rollover rights.",
   notice "Describe mandatory withholding absent direct transfer.",
   notice "Explain transfer within sixty days preserving exclusion.",
   notice "Describe applicable lump-sum and special employee rules.",
   notice "Explain differing distribution terms at the recipient plan.",
   notice "Use the following definitions for notice.",
   notice "Apply section 402(c) distribution eligibility.",
   notice "Apply section 402(c)(8)(B) destination tests."]

def deferralCorrectionRows (q : DeferralsAcrossEmployers) : List Finding :=
  let rule := instructionIf true
  let excess := deferralExcess q
  let denom := excess+q.returnableEarnings
  let corrected := min q.paidIncludingEarnings denom
  let timely := excess > 0 && q.noticeAcceptedOnTime &&
    q.repayment.any (fun d => d.valid && 20250101 ≤ d.stamp && d.stamp ≤ 20260415)
  let qualified := q.qualifiedLongServiceEmployer && q.creditedServiceMonths ≥ 180
  [amountIf true (excess-q.designatedRothInTotal),
   amountIf true 23500,
   instructionIf (excess > 0) "Permit corrective allocation and distribution of excess deferrals.",
   dateIf true ⟨2026,3,1⟩ ++ instructionIf true "Allocate to plans and notify by the first March 1.",
   dateIf true ⟨2026,4,15⟩ ++ instructionIf true "Pay allocated excess with year-end earnings by the first April 15.",
   rule "Permit distribution despite competing restrictions.",
   rule "Count amounts returned as employer contributions for the deferral test unless regulations provide otherwise.",
   amountIf timely corrected,
   shareIf timely (corrected*excess) denom,
   shareIf timely (corrected*q.returnableEarnings) denom ++ instructionIf timely "Include distributed earnings in the year of distribution.",
   amountIf timely 0 ++ instructionIf timely "Exempt corrective distribution from section 72(t).",
   ratioIf timely corrected denom,
   amountIf true (allDeferrals q),
   amountIf true q.cashOrDeferred,
   amountIf true q.sarSep,
   amountIf true (q.salary403b-q.oneTimeIrrevocable),
   amountIf true q.simple,
   amountIf true q.oneTimeIrrevocable ++ instructionIf true "Exclude irrevocable initial or equivalent section 403(b) elections.",
   rule "Index the $15,000 base under 415(d) from 2005, rounding increments down to $500.",
   rule "Ignore community property.",
   rule "Do not add undistributed taxable excess to section 72 investment.",
   amountIf qualified (longService403b q),
   amountIf qualified 3000,
   amountIf qualified (15000-q.pastLongService-q.pastLongServiceRoth),
   amountIf qualified q.pastLongService,
   amountIf qualified q.pastLongServiceRoth,
   amountIf qualified (5000*q.creditedServiceMonths/12-q.employerPriorDeferrals),
   rule "Limit to schools, hospitals, home health, health and welfare agencies, churches and specified affiliates.",
   countIf qualified 15,
   rule "Measure service under section 403(b).",
   rule "Omit self-employed matches from elective treatment except under 401(k)(3)(D)(ii)."]

def officerAndEmployerRows (x : EmployeeTaxChoices) : List Finding :=
  let rule := instructionIf true
  let sep := x.sepPaid > 0
  let excluded := if x.rothSEP then 0 else min x.sepPaid (min (x.sepPay/4) (70000-x.hceDisparity))
  let reacquired := !x.cashDistributionDuringGap && x.daysToReacquire.any (· ≤ 90+x.extendedByService)
  let replace := x.directStockExchange || reacquired
  let p := x.officer
  let amount := officerHealthExclusion p
  let officer := p.eligibleOfficerAndGovernmentPlan
  [rule "Apply employer SEP treatment.",
   amountIf sep excluded,
   instructionIf sep "Neither currently available nor an employee contribution within the applicable limit.",
   instructionIf sep "Salary reduction choice alone does not cause inclusion.",
   amountIf (sep && x.rothSEP) x.sepPaid,
   amountIf sep (x.sepPaid-excluded),
   amountIf sep (x.sepPay/4),
   amountIf sep (70000-x.hceDisparity),
   rule "Apply section 408(d) to SEP withdrawals.",
   rule "Include self-employed section 401(c)(1) individuals subject to lump-sum distinctions.",
   instructionIf replace "Ignore intervening stock trades for appreciation.",
   instructionIf replace "Limit carryover treatment to specified exchanges and reacquisitions.",
   instructionIf x.directStockExchange "Exchange employer securities for other employer securities.",
   instructionIf reacquired "Reinvest within ninety days or approved extension. Exclude participants paid cash in between.",
   rule "Apply corresponding SEP contribution and distribution rules to SIMPLE.",
   amountIf officer amount,
   amountIf officer 3000,
   amountIf officer p.aggregateTaxableValue,
   instructionIf officer "Use aggregate taxable value before basis and adjust other distributions.",
   rule "Use the safety officer definitions.",
   rule "Require a listed governmental 401(a), 403(a), 403(b) or 457 plan.",
   rule "Separate from service as a safety officer due to disability or at normal retirement age.",
   rule "Apply the statutory pre-fiscal-2013 safety officer definition.",
   rule "Include listed accident, health and qualified long-term care coverage for employee, spouse and dependents.",
   rule "Apply special premium-payment rules.",
   rule "Allow direct premium payments or payment to the worker.",
   instructionIf (officer && !p.directToInsurer) "Attach attestation of premiums at least equal to the distributed amount.",
   rule "Pool all eligible plans of this employer.",
   rule "Elect after separation as to undistributed plan amounts.",
   rule "Preserve section 401 qualification and avoid prohibited transaction status merely from this election.",
   amountIf officer (p.premiums-amount) ++ instructionIf officer "Remove excluded dollars from section 213 expenses.",
   amountIf officer (p.premiums-amount) ++ instructionIf officer "Remove excluded dollars from section 162(l)."]

def employeeTrustTaxRows (x : EmployeeTaxChoices) :=
  List.flatten [employerRolloverRows x.trust,stockAndRecipientRows x,deferralCorrectionRows x.deferrals,
    officerAndEmployerRows x]

def serviceAtHospital (months : Nat) : DeferralsAcrossEmployers :=
  {salary403b := 26600, qualifiedLongServiceEmployer := true, creditedServiceMonths := months,
   employerPriorDeferrals := 72000, pastLongService := 11000, pastLongServiceRoth := 1400,
   noticeAcceptedOnTime := true, repayment := some ⟨2026,4,15⟩, returnableEarnings := 8,
   paidIncludingEarnings := 508}

def deferredHospitalPayments : EmployeeTaxChoices :=
  {trust := {qualifiedExempt := true, taxableDistributed72 := 7500, toPlan := employerSplitBasis true},
   stock := companyStock 80000 false, stockMarketValue := 70000, deferrals := serviceAtHospital 180}

theorem fifteen_year_test_and_prior_roth_share_limit :
    longService403b (serviceAtHospital 179) = 0 ∧
    longService403b (serviceAtHospital 180) = 2600 ∧
    deferralExcess (serviceAtHospital 180) = 500 ∧
    deferralExcess {serviceAtHospital 180 with pastLongServiceRoth := 0} = 100 := by decide +kernel
end TaxLaw.CorporateEarningsLaw

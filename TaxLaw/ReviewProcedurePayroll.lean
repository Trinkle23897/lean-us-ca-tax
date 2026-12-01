import TaxLaw.ReviewProcedureCommon
import TaxLaw.RetentionQuarter

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw
open California (Date)
open California.Statute (plusDays)

/-- For leave dates with the same FFCRA headcount, enter each US employee
    once, including part-time, jointly employed and on-leave workers. -/
structure LeavePolicy where
  claim : LeaveFocus
  directAndIntegratedEmployeeCount : Nat
  additionalJointTemporaryAndDayLaborers : Nat
  favorsHighlyPaid : Bool
  favorsFullTime : Bool
  favorsByTenure : Bool
  workerIdsAcrossPayors : List Nat
  refundOrCreditPlusAdvancesCents : Nat
  deriving Repr, ToJson, FromJson

def policyBill (family : Bool) (x : LeavePolicy) : Option (Nat × Nat) := do
  let ids := x.workerIdsAcrossPayors
  let n := x.directAndIntegratedEmployeeCount + x.additionalJointTemporaryAndDayLaborers
  guard (ids.length == x.claim.leave.workers.length && ids.eraseDups.length == ids.length && ids.length ≤ n)
  let barred := x.favorsHighlyPaid || x.favorsFullTime || x.favorsByTenure ||
    x.claim.leave.discriminates family
  let policy := {x.claim.leave with employeesUnderFFCRA := n}
  let leave := if family then {policy with discriminatoryFamilyAvailability := barred}
    else {policy with discriminatorySickAvailability := barred}
  let days ← leave.days x.claim.quarter
  let bill := leaveSettlement x.claim.quarter leave days family
  return (bill.allowed,x.refundOrCreditPlusAdvancesCents-bill.allowed)

def policyTerms (family : Bool) (x : LeavePolicy) : Findings :=
  match policyBill family x with
  | none => [showIf true (.missing "Combine each worker's leave across all payors and reconcile the return and wage exclusions")]
  | some (allowed,excess) =>
    [showIf true (.cents allowed),
     showIf true (.units "erroneous credits including advances, cents" excess),
     showIf (excess > 0) (.duty "Assess excess as an underpayment of employer tax"),
     showIf x.claim.quarter.thirdPartyPayor (.duty "Report customer credits accurately and reconcile any advances")]

def sameLeavePolicy (family : Bool) : LeavePolicy :=
  ⟨leaveBenefitExample,11,1,false,false,false,[1],if family then 10765 else 54925⟩
def policyRule (family : Bool) := ReviewEvidence.rule (policyTerms family) (sameLeavePolicy family)

theorem leave_caps_joint_workers_and_tenure :
    policyBill false {sameLeavePolicy false with directAndIntegratedEmployeeCount := 498} = some (54925,0) ∧
    policyBill false {sameLeavePolicy false with directAndIntegratedEmployeeCount := 499} = some (0,54925) ∧
    policyBill true (sameLeavePolicy true) = some (10765,0) ∧
    policyBill true {sameLeavePolicy true with favorsByTenure := true} = some (0,10765) := by decide +kernel

structure HealthAllocation where
  history : RetentionClaim
  period : ReliefReturn
  employeeExcludingHealth : RetentionWages
  totalExpenseInCoverageTier : Nat
  afterTaxAndOtherNonexcludableAmounts : Nat
  totalEmployeeCoverageDays : Nat
  workerDaysInQuarter : Nat
  workerDaysDuringSuspension : Nat
  workerDaysIdleForQualifyingCause : Nat
  deriving Repr, ToJson, FromJson

def proRataHealth (x : HealthAllocation) : Option (Rat × Rat) := do
  let a := x.period
  let q := x.history
  let w := x.employeeExcludingHealth
  let r := q.claim a
  guard (Payroll.claimValid r && x.totalEmployeeCoverageDays > 0 &&
    x.afterTaxAndOtherNonexcludableAmounts ≤ x.totalExpenseInCoverageTier &&
    max x.workerDaysDuringSuspension x.workerDaysIdleForQualifyingCause ≤ x.workerDaysInQuarter &&
    x.workerDaysInQuarter ≤ x.totalEmployeeCoverageDays)
  let wages ← q.worker a w
  let days := if w.relatedPerson || !(q.active a && Payroll.qualifyingQuarter r) then 0
    else if q.distress || (q.small && (q.decline || Payroll.startup r)) then x.workerDaysInQuarter
    else if q.small then x.workerDaysDuringSuspension
    else if q.decline || q.governmentSuspension then x.workerDaysIdleForQualifyingCause else 0
  let expense := x.totalExpenseInCoverageTier - x.afterTaxAndOtherNonexcludableAmounts
  let alloc := Rat.divInt (expense * days) x.totalEmployeeCoverageDays
  return (alloc,min 10000 (wages + alloc))

def proRataTerms (x : HealthAllocation) : Findings :=
  match proRataHealth x with
  | none => [showIf true (.missing "Consistent wage totals, excludable costs and coverage-day counts on the same basis")]
  | some (cost,wage) =>
    [showIf true (.ratio cost.num cost.den),showIf true (.ratio wage.num wage.den),
     showIf true (.reference "US:3134/b/1")]

def suspensionCosts : HealthAllocation :=
  ⟨exampleSuspension,relief2021,{
   wholeQuarter := 11400,shutdownPeriod := 6700,
   excludedFromSelectedPeriod := {pppClaimed := 800, pppDenied := 400, otherIncompatibleCredits := 600}},
   8000,800,720,60,30,0⟩
def proRataRule : ReviewEvidence.Rule := ReviewEvidence.rule proRataTerms suspensionCosts

theorem only_suspension_days_at_eighty :
    proRataHealth suspensionCosts = some (300,6000) ∧
    proRataHealth {suspensionCosts with history := {exampleSuspension with current := ⟨79,some 100,none⟩}} =
      some (600,10000) ∧
    proRataHealth {suspensionCosts with totalEmployeeCoverageDays := 0} = none := by decide +kernel

inductive PPPProgram where
  | firstDraw | secondDraw
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Approved amount from the lender/SBA decision. Include only supporting
    costs actually reported on the forgiveness application. -/
structure ForgivenessRequest where
  program : PPPProgram
  disbursement : Date
  coveredThrough : Date
  payrollPaidOn : Date
  requestedForgiveness : Nat
  allowedByDecision : Option Nat
  claimedERCEligiblePayroll : Nat
  otherEligiblePayroll : Nat
  eligibleNonpayroll : Nat
  deriving Repr, ToJson, FromJson

def forgivenWages (x : ForgivenessRequest) : Option (Nat × Nat) := do
  let forgiven ← x.allowedByDecision
  -- Form 3508S (7/30/21), p. 4, counts disbursement as the first
  -- of 56–168 days. Its worked example runs from Monday to Sunday.
  guard (x.disbursement.valid && x.coveredThrough.valid && x.payrollPaidOn.valid &&
    (plusDays 55 x.disbursement).stamp ≤ x.coveredThrough.stamp &&
    x.coveredThrough.stamp ≤ (plusDays 167 x.disbursement).stamp &&
    x.disbursement.stamp ≤ x.payrollPaidOn.stamp && x.payrollPaidOn.stamp ≤ x.coveredThrough.stamp &&
    forgiven ≤ x.requestedForgiveness)
  let needed := max ((3*forgiven+4)/5) (forgiven-x.eligibleNonpayroll)
  let deemed := needed-x.otherEligiblePayroll
  guard (deemed ≤ x.claimedERCEligiblePayroll)
  return (deemed,x.claimedERCEligiblePayroll-deemed)

def forgivenessTerms (x : ForgivenessRequest) : Findings :=
  [showIf true (.reference (if x.program == .firstDraw then "15 USC 636m(g)" else "15 USC 636(a)(37)(J)"))] ++
  match forgivenWages x with
  | none => [showIf true (.missing "Loan forgiveness decision, reported expenses and payroll paid within the elected covered period")]
  | some (used,available) =>
    [showIf true (.units "ERC wages needed for forgiveness in whole dollars" used),
     showIf true (.units "wages remaining for ERC under the PPP test" available)]

def partialForgiveness : ForgivenessRequest :=
  ⟨.secondDraw,⟨2021,5,31⟩,⟨2021,9,30⟩,⟨2021,9,17⟩,800,some 400,800,0,0⟩
def forgivenessRule : ReviewEvidence.Rule := ReviewEvidence.rule forgivenessTerms partialForgiveness

theorem only_reported_costs_support_forgiveness :
    forgivenWages partialForgiveness = some (400,400) ∧
    forgivenWages {partialForgiveness with eligibleNonpayroll := 300} = some (240,560) ∧
    forgivenWages {partialForgiveness with allowedByDecision := some 0} = some (0,800) ∧
    forgivenWages {partialForgiveness with allowedByDecision := none} = none := by decide +kernel

/-- One common-law worker in an aggregated employer group, including a
    leased-back worker. The group's history is common to every payroll.
    Payment identifiers refer to actual disbursements, independent of payor. -/
structure RetentionPayment where
  paymentId : Nat
  claimantIsCommonLawEmployer : Bool
  wages : RetentionWages
  deriving Repr, ToJson, FromJson

structure CombinedPayroll where
  groupHistory : RetentionClaim
  period : ReliefReturn
  paymentsForOneWorker : List RetentionPayment
  othersQualifiedByWorker : List Nat
  aggregate941Filer : Bool
  prior941NeedsCorrection : Bool
  customerAdvance7200 : Bool
  deriving Repr, ToJson, FromJson

def combinedWorker (x : CombinedPayroll) : Option (Nat × Rat) := do
  let q := x.groupHistory
  let a := x.period
  let ids := x.paymentsForOneWorker.map (·.paymentId)
  guard (ids.eraseDups.length == ids.length)
  let costs ← x.paymentsForOneWorker.mapM fun p => do
    let wage ← q.worker a p.wages
    return (wage,if p.claimantIsCommonLawEmployer then wage else 0)
  let total := (costs.map Prod.fst).sum
  let customer := (costs.map Prod.snd).sum
  let r ← (Payroll.screenERC {(q.claim a) with qualifiedByWorker := total::x.othersQualifiedByWorker}).toOption
  let factor := min 10000 total
  let denominator := total * (factor + (x.othersQualifiedByWorker.map (min 10000)).sum)
  let amount := if denominator == 0 then 0
    else Rat.divInt (r.unbarredCents * factor * customer) (100 * denominator)
  return (factor,amount)

def reportingTerms (x : CombinedPayroll) : Findings :=
  let third := x.period.thirdPartyPayor
  [showIf third (.duty "The customer accounts for the credit and is responsible for improper claims. The third-party payor reports the customer's information accurately."),
   showIf true (.duty (if x.prior941NeedsCorrection then "Use Form 941-X for the affected Form 941 quarter"
     else "Report credit, qualified wages and allocable health expenses on Form 941")),
   showIf (third && x.aggregate941Filer) (.duty "Attach Schedule R identifying the common-law employer"),
   showIf (third && x.customerAdvance7200) (.duty "Give the payor a copy of the customer's Form 7200 and reconcile advances"),
   showIf (Payroll.barredAfterOBBB (x.groupHistory.claim x.period)) (.barred "Allowance or refund under P.L. 119-21 §70605(d)")] ++
  match combinedWorker x with
  | none => [showIf true (.missing "Distinct payments for one worker and common group history, using the same comparison quarter")]
  | some (cap,share) =>
    [showIf true (.units "capped qualified wages across group in dollars" cap),
     showIf true (.ratio share.num share.den)]

def oneCustomer : CombinedPayroll :=
  ⟨exampleSuspension,relief2021,[⟨1,true,{
    wholeQuarter := 12000,shutdownPeriod := 7000,
    excludedFromSelectedPeriod := {pppClaimed := 800,pppDenied := 400,otherIncompatibleCredits := 600}}⟩],
    [],false,true,false⟩
def reportingRule : ReviewEvidence.Rule := ReviewEvidence.rule reportingTerms oneCustomer

theorem leaseback_cannot_reset_cap :
    let w : RetentionPayment := ⟨2,false,{wholeQuarter := 6000,shutdownPeriod := 6000}⟩
    let y := {oneCustomer with paymentsForOneWorker := w::oneCustomer.paymentsForOneWorker}
    combinedWorker oneCustomer = some (6000,4200) ∧
    combinedWorker y = some (10000,3500) ∧
    combinedWorker {y with paymentsForOneWorker := w::y.paymentsForOneWorker} = none ∧
    combinedWorker {y with period := {relief2021 with claimFiled := ⟨2024,2,1⟩}} = some (10000,0) := by decide +kernel

end TaxLaw.ReviewProcedure

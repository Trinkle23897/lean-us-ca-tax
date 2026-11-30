import TaxLaw.CombinedAndCharitablePlanTests
import TaxLaw.PensionSpinAndLeasedStaff
import TaxLaw.WeeklyYear

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

/-- Calendar plan year with scheduled compensation dates supplied through the first applicable payday. -/
structure AutomaticPlanCorrection where
  inadvertentBenefitOverpayment : Bool := false
  eligibleNotEnrolled : Bool := false
  allInitialAndOtherNotices : Bool := false
  remindersAndRequestedDocuments : Bool := false
  coveredErrorAndUniformCorrection : Bool
  errorYear : Nat
  payroll : List Date
  employeeReport : Option Date
  deferralsBegin : Date
  notice : Date
  contentsCompliant : Bool
  missedMatchWithEarnings : Nat
  paid : Nat
  paidOn : Date
  laterPaymentStillReasonable : Bool
  deriving Repr, FromJson, ToJson

def laterMonthEnd (d : Date) (months : Nat) :=
  let m := ISO.afterMonths {d with day := 1} months
  AccountingYear.monthEnd m.year m.month

def regularCorrectionTrigger (x : AutomaticPlanCorrection) : Date :=
  ⟨x.errorYear+1,10,15⟩

def firstAffectedPayday (x : AutomaticPlanCorrection) : Option Date :=
  let ordinary := regularCorrectionTrigger x
  let reported := (x.employeeReport.map (fun d => laterMonthEnd d 1)).getD ordinary
  let trigger := min ordinary.stamp reported.stamp
  x.payroll.foldl (fun prior d =>
    if d.valid && d.stamp ≥ trigger && prior.all (fun p => d.stamp < p.stamp)
    then some d else prior) none

def protectionAfterError (x : AutomaticPlanCorrection) :=
  x.coveredErrorAndUniformCorrection && x.contentsCompliant &&
  x.deferralsBegin.valid && x.notice.valid && x.errorYear ≤ x.deferralsBegin.year &&
  x.employeeReport.all (fun d => d.valid && x.errorYear ≤ d.year) &&
  (firstAffectedPayday x).any (fun d => x.deferralsBegin.stamp ≤ d.stamp) &&
  x.notice.stamp ≤ (Statute.plusDays 45 x.deferralsBegin).stamp &&
  (x.missedMatchWithEarnings == 0 || (x.paidOn.valid && x.paid ≥ x.missedMatchWithEarnings &&
    (x.laterPaymentStillReasonable || x.paidOn.stamp ≤ (laterMonthEnd x.deferralsBegin 6).stamp)))

def automaticRestorationRows (x : AutomaticPlanCorrection) : List Finding :=
  let rule := instructionIf true
  let reduced := x.eligibleNotEnrolled && x.allInitialAndOtherNotices && x.remindersAndRequestedDocuments
  let limit := firstAffectedPayday x
  let fixed := protectionAfterError x
  [instructionIf x.inadvertentBenefitOverpayment "Preserve listed plan, public plan, church plan and trust qualification for inadvertent payments.",
   rule "Permit nonrecoupment from participants or others.",
   rule "Permit amendments increasing past or reducing future benefits to adjust payments.",
   rule "Retain protection despite corrective actions.",
   rule "Reduce future payments to correct amounts.",
   rule "Seek reimbursement from responsible parties.",
   rule "Maintain minimum funding obligations and benefit-payment funding.",
   rule "Observe section 401(a)(17) and 415 limits with approved recoupment methods.",
   rule "Refer treatment and recovery of overpayments to Treasury guidance.",
   instructionIf reduced "Suspend other tax-code disclosures for this unenrolled defined contribution participant.",
   rule "Require annual eligibility and election deadline reminders.",
   rule "Provide requested documents ordinarily owed.",
   rule "Apply the unenrolled definition.",
   rule "Require eligibility.",
   rule "Require prior initial materials.",
   rule "Give the ERISA summary plan description.",
   rule "Provide all other initial ERISA and tax notices.",
   rule "Require nonparticipation.",
   rule "Observe additional Treasury criteria after Labor consultation.",
   rule "Renew initial disclosures when eligibility resumes after a lapse.",
   rule "Use ERISA 111(c) annual reminders.",
   instructionIf fixed "Preserve qualification under 401(a), 403(b), 408 or 457(b).",
   rule "Require a reasonable administrative error.",
   rule "Cover automatic enrollment or escalation and affirmative election implementation.",
   rule "Cover wrongly excluding workers from elective participation.",
   rule "Correct prospectively by implementing deferrals or opportunity to elect.",
   optionalDate limit,
   dateIf true (regularCorrectionTrigger x),
   optionalDate (x.employeeReport.map (fun d => laterMonthEnd d 1)),
   amountIf true x.missedMatchWithEarnings,
   rule "Require nondiscriminatory correction for all similarly situated participants.",
   dateIf true (Statute.plusDays 45 x.deferralsBegin),
   rule "Require notice content under Treasury guidance.",
   rule "Permit corrections after employment ends or identification by IRS.",
   amountIf fixed 0 ++ instructionIf fixed "No required replacement of missed employee deferrals.",
   rule "Implement correction standards by regulation or general guidance.",
   dateIf true (laterMonthEnd x.deferralsBegin 6) ++ instructionIf true "Payment by this date meets the reasonable-period safe harbor in Notice 2024-2.",
   rule "Follow prescribed notice contents.",
   rule "Determine corrective match under prescribed rules.",
   rule "Adjust for missed earnings.",
   rule "Apply additional necessary guidance."]

def payrollAfterComplaint (noticed : Nat) : AutomaticPlanCorrection :=
  {coveredErrorAndUniformCorrection := true, errorYear := 2024,
   payroll := [⟨2025,1,31⟩,⟨2025,2,28⟩,⟨2025,10,17⟩], employeeReport := some ⟨2025,1,5⟩,
   deferralsBegin := ⟨2025,2,28⟩, notice := ⟨2025,4,noticed⟩, contentsCompliant := true,
   missedMatchWithEarnings := 850, paid := 850, paidOn := ⟨2025,8,31⟩, laterPaymentStillReasonable := false}

theorem complaint_accelerates_correction_and_notice :
    firstAffectedPayday (payrollAfterComplaint 14) = some ⟨2025,2,28⟩ ∧
    firstAffectedPayday {payrollAfterComplaint 14 with employeeReport := none} = some ⟨2025,10,17⟩ ∧
    protectionAfterError (payrollAfterComplaint 14) = true ∧
    protectionAfterError (payrollAfterComplaint 15) = false := by decide +kernel

structure EmployeeBenefitScope where
  employer : EmployerRelationships := {}
  group : PlanAdministration := {}
  division : Option PensionDivision := none
  workforce : Option BenefitWorkforce := none
  order : Option FamilyPensionOrder := none
  lines : Option EmployerAndLine := none
  military : Option ReturningServiceMember := none
  catchup : Option RetirementLaw.AtLimit := none
  priorWages : Nat := 0
  automatic : Option AutomaticWithdrawal := none
  combined : Option CombinedCoverage := none
  charity : Option CharitablePlanTests := none
  correction : Option AutomaticPlanCorrection := none
  deriving Repr, ToJson, FromJson

def employeeBenefitScopeRows (x : EmployeeBenefitScope) :=
  let w := x.automatic.getD (annualWithdrawal 1)
  let h := x.lines.getD (testsLine 0)
  let grouped := x.workforce.any (affiliatedEmployer414 x.employer)
  List.flatten [
    sponsorControlRows x.employer, administratorRows x.group,
    whenPlanApplies x.division.isSome (pensionDivisionRows (x.division.getD (dividingPlanAssets 75000))),
    whenPlanApplies x.workforce.isSome (serviceEmployerRows x.employer (x.workforce.getD (contractedOffice 6))),
    whenPlanApplies x.order.isSome (orderQualificationRows (x.order.getD (decisionOnFormerSpouse 16))),
    whenPlanApplies x.lines.isSome (workforceAndLinesRows {h with affiliatedServices := h.affiliatedServices || grouped}),
    whenPlanApplies x.military.isSome (militaryAccrualRows (x.military.getD {})),
    whenPlanApplies x.catchup.isSome (catchupEntitlementRows (x.catchup.getD (RetirementLaw.ageCap 60)) x.priorWages),
    whenPlanApplies x.automatic.isSome (automaticPaymentRows w),
    [instructionIf (x.automatic.isSome && permissibleWithdrawal w)
      "Omit permissible withdrawals from the deferral test and section 402(g)(1) limit."],
    whenPlanApplies x.combined.isSome (combinedPlanRows (x.combined.getD (combinedAtAge 30))),
    whenPlanApplies x.charity.isSome (pensionNonprofitRows (x.charity.getD {})),
    whenPlanApplies x.correction.isSome (automaticRestorationRows (x.correction.getD (payrollAfterComplaint 14)))]

def serviceAndEnrollmentReturn : EmployeeBenefitScope :=
  {military := some (reenrollmentAfterService 3), automatic := some (annualWithdrawal 1),
   catchup := some (RetirementLaw.ageCap 63), priorWages := 190000, correction := some (payrollAfterComplaint 14),
   combined := some (combinedAtAge 30), order := some (decisionOnFormerSpouse 16)}

def aggregatedSponsorTests : EmployeeBenefitScope :=
  {employer := linkedCharities 8000, workforce := some (contractedOffice 6), lines := some (testsLine 10),
   division := some (dividingPlanAssets 75000),
   charity := some {allCharitableMultipleIn2010 := true,nonMultiDefinedBenefit := true}}
end TaxLaw.CorporateEarningsLaw

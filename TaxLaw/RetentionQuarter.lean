import TaxLaw.PaidLeavePlans

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

structure ComparisonQuarter where
  revenue : Nat := 0
  sameQuarter2019 : Option Nat := none
  ifNewEmployer2020 : Option Nat := none
  deriving Repr, ToJson, FromJson

def ComparisonQuarter.reference (x : ComparisonQuarter) :=
  x.sameQuarter2019.getD (x.ifNewEmployer2020.getD 0)

structure RetentionWages where
  /-- Amounts include properly allocated health expense. -/
  wholeQuarter : Nat
  shutdownPeriod : Nat := 0
  idleBecauseOfQualifyingCircumstance : Nat := 0
  excludedFromSelectedPeriod : WageUse := {}
  relatedPerson : Bool := false
  deriving Repr, ToJson, FromJson

structure RetentionClaim where
  businessBegan : Date
  engagedDuringQuarter : Bool
  governmentSuspension : Bool
  current : ComparisonQuarter
  electPrior : Option ComparisonQuarter := none
  averageAnnualReceipts : Nat
  averageFullTimeInBaseYear : Nat
  avgQuarterPayInBaseYear : Nat
  electedSeasonalQuarterPay : Option Nat := none
  employees : List RetentionWages
  advanceCents : Nat := 0
  failedToReconcile : Bool := false
  assessmentDisallowsWageCredit : Bool := false
  deriving Repr, ToJson, FromJson

def RetentionClaim.measured (q : RetentionClaim) := q.electPrior.getD q.current

def RetentionClaim.claim (q : RetentionClaim) (a : ReliefReturn) : Payroll.Retention :=
  ⟨a.year,a.quarter,q.governmentSuspension,q.measured.revenue,q.measured.reference,
    q.businessBegan,q.averageAnnualReceipts,[],a.claimFiled,a.seekingRefund,a.valid⟩

def RetentionClaim.active (q : RetentionClaim) (a : ReliefReturn) :=
  a.kind != .federal && a.kind != .stateLocal &&
    (q.engagedDuringQuarter || a.kind==.publicHospital || a.kind==.publicUniversity)

def RetentionClaim.small (q : RetentionClaim) := decide (q.averageFullTimeInBaseYear≤500)

def RetentionClaim.distress (q : RetentionClaim) := decide (10*q.measured.revenue<q.measured.reference)
def RetentionClaim.decline (q : RetentionClaim) := decide (5*q.measured.revenue<4*q.measured.reference)

/-- Authorized costs under the selected route. No wages allocated to a leave
    credit or excluded related employee may also enter the ERC amount. -/
def RetentionClaim.worker (q : RetentionClaim) (a : ReliefReturn) (w : RetentionWages) : Option Nat := do
  let r := q.claim a
  let other := w.excludedFromSelectedPeriod
  guard (w.shutdownPeriod≤w.wholeQuarter && w.idleBecauseOfQualifyingCircumstance≤w.wholeQuarter &&
    other.pppDenied≤other.pppClaimed)
  if w.relatedPerson || !(q.active a && Payroll.qualifyingQuarter r) then return 0
  let selected :=
    if q.distress || (q.small && (q.decline || Payroll.startup r)) then w.wholeQuarter
    else if q.small then w.shutdownPeriod
    else if q.decline || q.governmentSuspension then w.idleBecauseOfQualifyingCircumstance
    else 0
  guard (other.excluded≤selected)
  return selected-other.excluded

structure QuarterRelief where
  facts : LeaveFocus
  retention : Option RetentionClaim := none
  employeeIndex : Nat := 0
  deriving Repr, ToJson, FromJson

structure PeriodRelief where
  paidSick : ReliefSplit
  paidFamily : ReliefSplit
  leaveGrossIncomeIncreaseCents : Nat
  retention : Option Payroll.Assessment
  cappedByRetentionWorker : List Nat
  retentionAdvanceCeilingCents : Nat
  erc : ReliefSplit
  leaveAssessmentFloor : Date
  ercAssessmentFloor : Option Date
  protectedDeductionRefundThrough : Option Date
  deriving Repr, DecidableEq, ToJson

def pandemicQuarter (x : QuarterRelief) : Option PeriodRelief := do
  let a := x.facts.quarter
  let l := x.facts.leave
  let days ← l.days a
  let s := leaveSettlement a l days false
  let f := leaveSettlement a l days true
  let gross := s.allowed+f.allowed
  let empty : PeriodRelief := ⟨s,f,gross,none,[],0,settleAdvance 0 0 0,a.assessmentFloor false,none,none⟩
  let some q := x.retention | return empty
  let wages ← q.employees.mapM (q.worker a)
  let result ← (Payroll.screenERC {(q.claim a) with qualifiedByWorker := wages}).toOption
  let ok := q.active a && result.quarterEligible
  let assessment := {result with quarterEligible := ok,startupLimit := ok && result.startupLimit}
  let erc := settleAdvance result.unbarredCents (a.employmentTax-gross) q.advanceCents
  let ceiling := if ok && q.small then 70*(q.electedSeasonalQuarterPay.getD q.avgQuarterPayInBaseYear) else 0
  let floor := a.assessmentFloor true
  let protect := q.assessmentDisallowsWageCredit && a.assessmentDay.stamp>20250704
  return {empty with
    retention := some assessment,erc := erc,cappedByRetentionWorker := wages.map (min 10000),
    retentionAdvanceCeilingCents := ceiling,ercAssessmentFloor := some floor,
    protectedDeductionRefundThrough := if protect then some floor else none}

def relief2021 : ReliefReturn := {
  kind := .privateTrade,groupPayrollAndHistoryVerified := true,year := 2021,quarter := 3,
  employerHICents := 50000,originalFiled := ⟨2021,10,31⟩,deemedFiled6501 := ⟨2022,4,15⟩,
  claimFiled := ⟨2024,1,31⟩,seekingRefund := ⟨2025,7,5⟩,assessmentDay := ⟨2025,8,1⟩}

def paidVaccineDay : LeavePayment := {
  serviceDay := ⟨2021,9,17⟩,family := false,reason := .vaccination,expansionOrSickActSatisfied := true,
  qualifiedPay := 500,hoursAllowed := 8,bargainedPensionRate := 4,remainingEmployerSocialBaseForThisPay := 500}

def leaveBenefitExample : LeaveFocus :=
  let family := {paidVaccineDay with family := true,serviceDay := ⟨2021,9,21⟩}
  let last := {family with serviceDay := ⟨2021,9,22⟩}
  let employee : LeaveClaim := ⟨9,11900,[paidVaccineDay,family,last]⟩
  {quarter := relief2021,leave := {employeesUnderFFCRA := 12,workers := [employee]}}

def exampleSuspension : RetentionClaim := {
  businessBegan := ⟨2010,1,1⟩,engagedDuringQuarter := true,governmentSuspension := true,
  current := ⟨80,some 100,none⟩,averageAnnualReceipts := 600000,averageFullTimeInBaseYear := 12,
  avgQuarterPayInBaseYear := 75000,employees := [{
    wholeQuarter := 12000,shutdownPeriod := 7000,
    excludedFromSelectedPeriod := {pppClaimed := 800,pppDenied := 400,otherIncompatibleCredits := 600}}]}

def paidReliefExample (claimOnTime : Bool) : QuarterRelief :=
  let a := if claimOnTime then relief2021 else {relief2021 with claimFiled := ⟨2024,2,1⟩}
  {facts := {leaveBenefitExample with quarter := a},retention := some exampleSuspension}

theorem suspended_at_eighty_only_uses_shutdown_wages :
    (pandemicQuarter (paidReliefExample true)).map (fun x =>
      (x.paidSick.allowed,x.paidFamily.allowed,x.erc.excessRefundable)) =
        some (54925,10765,420000) := by decide +kernel

theorem later_claim_denied_new_assessment_floor :
    (pandemicQuarter (paidReliefExample false)).map (fun x => (x.erc.allowed,x.ercAssessmentFloor)) =
      some (0,some ⟨2030,2,1⟩) := by decide +kernel

end TaxLaw.BusinessCreditsLaw

import TaxLaw.PensionWithholding
namespace TaxLaw.Payroll
open Lean SourceReading

structure W2Status where
  chapter21Or24WithholdingOrOneAllowRequired : Bool
  tradeEmployerPaysEmployee : Bool
  terminatedEarlyRequested : Option Date
  missingOnlyNewTipOccupationOrOvertimeDetails : Bool
  fullAmountsOtherwiseReportedCorrectlyAndTimely : Bool
def oweStatement (u : W2Status) :=
  u.chapter21Or24WithholdingOrOneAllowRequired || u.tradeEmployerPaysEmployee
-- Civil day ordinals for the unadjusted statutory deadlines before
-- §7503 and regulations. Early request assumed after final wages.
def beforeWeekend (u : W2Status) :=
  let regular := civilDay ⟨2026,1,31⟩
  match u.terminatedEarlyRequested with
    | none => regular
    | some t => min regular (civilDay t+30)
def n62 (y : Nat) (u : W2Status) := y == 2025 &&
  u.missingOnlyNewTipOccupationOrOvertimeDetails && u.fullAmountsOtherwiseReportedCorrectlyAndTimely
def wageReport : Article "US:6051" :=
  ⟨direct oweStatement (fun t => (beforeWeekend t,n62 2025 t))⟩
def coverageReport : Article "US:6052" :=
  ⟨direct (fun v : Bool × Nat => v.1 && v.2 > 0)
     (fun v => (v.2,"report includible cost as if sole employer; January 31 following year"))⟩
theorem relief_only_2025 (v : W2Status) (year : Nat) (other : year ≠ 2025) :
    n62 year v = false := by simp [n62,other]

structure Dining where
  designatedOnPremisesTippingUsual : Bool
  highReceiptsMonthTotalMinutes : Nat
  daysHigh : Nat
  lowReceiptsMonthTotalMinutes : Nat
  daysLow : Nat
  coveredPeriodNetReceipts : Nat
  aggregateTipsReported : Nat
  authorizedLowerBP : Option Nat
  thisWorkerCashThisMonth : Nat
  postedEmployeeTaxOnReportedTipsCents : Nat
  collectibleOnReportedCents : Nat
  unreportedTaxCents : Nat
  reasonableNoWillfulNeglect : Bool
  eligibleMonthlyWageTipsMealScopeNoSpecialRules : Bool
  deriving Repr, ToJson, FromJson
structure TipAccount where
  employeeReportsByNextMonth10 : Bool
  employerReportsShortfallCents : Nat
  establishmentAllocatesCents : Nat
  addition6652bCents : Nat
  deriving Repr, ToJson
def Dining.dailyHourNumerator2024 (v : Dining) :=
  v.highReceiptsMonthTotalMinutes*v.daysLow + v.lowReceiptsMonthTotalMinutes*v.daysHigh
def Dining.dailyHourDenominator2024 (v : Dining) := 120*v.daysHigh*v.daysLow
def validRestaurant (v : Dining) :=
  v.eligibleMonthlyWageTipsMealScopeNoSpecialRules && v.dailyHourDenominator2024 > 0 &&
  v.daysHigh ≤ 31 && v.daysLow ≤ 31 &&
  !(v.authorizedLowerBP.any (fun n => n < 200 || n ≥ 800)) &&
  v.postedEmployeeTaxOnReportedTipsCents+v.unreportedTaxCents ≤ 100*v.thisWorkerCashThisMonth &&
  (v.thisWorkerCashThisMonth ≥ 20 || (v.unreportedTaxCents == 0 && v.postedEmployeeTaxOnReportedTipsCents == 0))
def employeeReports (x : Dining) : TipAccount :=
  let allocate := x.designatedOnPremisesTippingUsual && x.dailyHourNumerator2024 > 80*x.dailyHourDenominator2024
  let due := x.postedEmployeeTaxOnReportedTipsCents-x.collectibleOnReportedCents
  let omitted := if x.reasonableNoWillfulNeglect then 0 else (x.unreportedTaxCents+1)/2
  ⟨decide (x.thisWorkerCashThisMonth ≥ 20),due,
    if allocate then tax x.coveredPeriodNetReceipts (x.authorizedLowerBP.getD 800) -
       100*x.aggregateTipsReported else 0,omitted⟩
def chargeTips : Article "US:6053" := ⟨direct validRestaurant employeeReports⟩
def diningTips (x : Dining) : Except String TipAccount :=
  if validRestaurant x then .ok (employeeReports x) else
    .error "Reconcile individual employee tips, month, computed taxes and permitted allocation rate."
def waitStaff (n : Nat) : Dining :=
  ⟨true,144000,20,60000+n,25,150000,7000,none,2200,15300,8000,1530,false,true⟩
theorem small_staff (u : Dining) (small : u.dailyHourNumerator2024 ≤ 80*u.dailyHourDenominator2024) :
    (employeeReports u).establishmentAllocatesCents = 0 := by
  have h : ¬ u.dailyHourNumerator2024 > 80*u.dailyHourDenominator2024 := by omega
  simp [employeeReports,h]

structure Lapse where
  duty6051 : Bool
  duty6053b : Bool
  willfullyFalseOrFailed : Bool
  convicted : Bool
  failures : Nat
def assessCivil : Article "US:6674" :=
  ⟨direct (fun x : Lapse => (x.duty6051 || x.duty6053b) && x.willfullyFalseOrFailed)
     (fun x => 50*x.failures)⟩
def criminalEnvelope : Article "US:7204" :=
  ⟨direct (fun x : Lapse => x.duty6051 && x.willfullyFalseOrFailed && x.convicted)
      (fun _ => ("section text per offense; other fine statutes reserved",1000,1,"or both"))⟩
structure Correction where
  sectionNo : Nat
  due : Nat
  paid : Nat
  allowedUnderRegulations : Bool
def underRemitted : Article "US:6205" :=
  ⟨direct (fun c : Correction => [3101,3111,3201,3221,3402].contains c.sectionNo && c.paid<c.due)
    (fun x => (x.due-x.paid,if x.allowedUnderRegulations then "interest-free adjustment" else "assess and collect"))⟩
def returnedToAgent : Article "US:6414" :=
  ⟨direct (fun x : Nat × Nat × Nat => [3,4,24].contains x.1)
    (fun (_,overpaid,actuallyWithheldFromRecipient) => overpaid-actuallyWithheldFromRecipient)⟩
end TaxLaw.Payroll

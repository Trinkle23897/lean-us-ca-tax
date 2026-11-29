import TaxLaw.ForeignInsurers
namespace TaxLaw.Insurers
open Lean SourceReading

-- Rates are basis points; each entry covers a whole or started month.
-- The daily alternative below is used only where a statute authorizes it.
def underpaymentBP (irsPrecedingHalfYearFirstMonth : Nat) := irsPrecedingHalfYearFirstMonth+300
def refundBP (first13WeekBondEquivalentRateBP : Nat) := ((first13WeekBondEquivalentRateBP+50)/100)*100
def simpleCents (principalCents : Nat) (daily : Bool) (annualBPPerUnit : List Nat) :=
  let d := (if daily then 365 else 12)*10000
  (principalCents*annualBPPerUnit.sum + d/2)/d
def modifiedInterest : Article "CA:6591.5" :=
  ⟨direct (fun _ => true) (fun p : Bool × Nat × List Nat => simpleCents p.2.1 false
      (p.2.2.map (if p.1 then underpaymentBP else refundBP)))⟩

def annualDay (calendarYear : Nat) (marine : Bool) :=
  (calendarYear+1)*10000 + if marine then 615 else 401
def marineDates : Article "CA:12107" :=
  ⟨direct (fun r : Nat × Bool => r.2)
    (fun r => (annualDay r.1 true,"use in place of April 1 for interest, penalty and limitations"))⟩
def insurerDates : Article "CA:12301" :=
  ⟨direct (fun _ => true) (fun r : Nat × Bool => annualDay r.1 r.2)⟩
def installments (calendarYear : Nat) :=
  [401,601,901,1201].map (fun d => calendarYear*10000+d)
def quarterDates : Article "CA:12253" :=
  ⟨direct (fun _ => true) (fun yr => (installments yr,Office.stateController,Office.insuranceCommissioner))⟩

def discretionary (prepay goodCause : Bool) (requestDaysAfter : Int) (grantedDays : Nat) :=
  let limit := if prepay then 10 else 30
  if goodCause && requestDaysAfter ≤ (limit:Int) && grantedDays ≤ limit then grantedDays else 0
def extensionR (quarter : Bool) :=
  direct (fun _ => true) (fun p : Bool × Int × Nat =>
    (discretionary quarter p.1 p.2.1 p.2.2,"original interest period continues"))
def quarterlyExtension : Article "CA:12255" := ⟨extensionR true⟩
def annualExtension : Article "CA:12306" := ⟨extensionR false⟩
def extendedInterest : Article "CA:12307" :=
  ⟨direct (fun _ => true) (fun p : Nat × Bool × Nat × List Nat =>
      (annualDay p.1 p.2.1, simpleCents p.2.2.1 false p.2.2.2))⟩

def entry (priorCents : Nat) := decide (priorCents ≥ 2000000)
def mustTransfer (annualCents : Nat) := decide (annualCents > 2000000)
def canExcuse (ceased : Bool) (thisYearCents : Nat) := ceased || thisYearCents < 2000000
def prepay (required : Bool) (priorReportCents acquiredReportCents : Nat) :=
  if required then (priorReportCents+acquiredReportCents+2)/4 else 0

structure DepositPlan where
  classOfCompany : Carrier
  transactingCA : Bool
  priorAnnualTestCents : Nat
  priorRegularReportCents : Nat
  acquiredInsurerRegularReportCents : Nat
  currentGrossAnnualCents : Nat
  currentEstimatedAnnualCents : Nat
  stateFoundCeased : Bool
  commissionerSatisfiedAndRelieved : Bool
  currentNetRegularCents : Nat
  currentOtherTaxCents : Nat
  quarterlyPrincipalPaidCents : Nat
  electCreditNext : Bool
  regularBasesExcludingMarineRetaliatoryAndAnyHealthAdjustmentChecked : Bool
  deriving Repr, ToJson, FromJson
def released (x : DepositPlan) :=
  x.commissionerSatisfiedAndRelieved && canExcuse x.stateFoundCeased x.currentEstimatedAnnualCents
def obligation (x : DepositPlan) :=
  generalTax x.classOfCompany x.transactingCA && entry x.priorAnnualTestCents && !released x
def scheduled (x : DepositPlan) :=
  prepay (obligation x) x.priorRegularReportCents x.acquiredInsurerRegularReportCents
def checkInstallments (x : DepositPlan) :=
  x.regularBasesExcludingMarineRetaliatoryAndAnyHealthAdjustmentChecked &&
  x.currentNetRegularCents ≤ x.currentGrossAnnualCents &&
  (!x.commissionerSatisfiedAndRelieved || canExcuse x.stateFoundCeased x.currentEstimatedAnnualCents)
def filingThreshold : Article "CA:12251" := ⟨direct checkInstallments obligation⟩
def amountRequired : Article "CA:12254" := ⟨direct checkInstallments scheduled⟩
def equalPrepayment : Article "CA:12259" :=
  ⟨direct (fun x => checkInstallments x && x.classOfCompany == .compensationFund) scheduled⟩
def discretionToRelieve : Article "CA:12260" :=
  ⟨direct checkInstallments (fun x => (canExcuse x.stateFoundCeased x.currentEstimatedAnnualCents, released x))⟩

structure Carry where
  regularRemaining : Nat
  firstApplied : Nat
  excessLeftForCreditOrRefund : Nat
  deriving DecidableEq, Repr, ToJson

def apportion (elected : Bool) (paid actual nextQ1 : Nat) : Carry :=
  let excess := paid-actual
  let app := if elected then min nextQ1 excess else 0
  ⟨actual-paid,app,excess-app⟩
def paymentsAgainst : Article "CA:12256" :=
  ⟨direct (fun p : Nat × Nat × Nat => p.2.1+p.2.2 ≤ p.1) (fun p => p.1-p.2.1-p.2.2)⟩
def excessQuarter : Article "CA:12257" :=
  ⟨direct (fun _ => true) (fun p : Bool × Nat × Nat × Nat => apportion p.1 p.2.1 p.2.2.1 p.2.2.2)⟩

structure Calendar where
  currentQuarterlyCents : Nat
  lastTaxOverEFTThreshold : Bool
  currentTaxOverEFTThreshold : Bool
  unadjustedDates : List Nat
  nextFirstCents : Nat
  annualSettlementCents : Carry
  separateOtherTaxesCents : Nat
  deriving DecidableEq, Repr, ToJson
def schedule (x : DepositPlan) : Except String Calendar := do
  if !checkInstallments x then throw "Establish the applicable tax bases, due-date adjustments, and exercise of any authorized relief."
  let next := prepay (generalTax x.classOfCompany x.transactingCA &&
    !x.stateFoundCeased && entry x.currentGrossAnnualCents) x.currentGrossAnnualCents 0
  return ⟨scheduled x, mustTransfer x.priorAnnualTestCents, mustTransfer x.currentGrossAnnualCents,
      if obligation x then installments 2025 else [], next,
      apportion x.electCreditNext x.quarterlyPrincipalPaidCents x.currentNetRegularCents next,
      x.currentOtherTaxCents⟩
def depositExample (prior : Nat) (relieved := false) : DepositPlan :=
  let curr := if relieved then 1800000 else 2400000
  ⟨.privateInsurer,true,prior,prior,0,curr,curr,false,relieved,curr-650000,32500,
    if entry prior && !relieved then prior else 0,true,true⟩

theorem deposit_boundary (prior : Nat) :
    (entry prior = true ∧ mustTransfer prior = false) ↔ prior = 2000000 := by
  simp [entry,mustTransfer]; omega
theorem allocate_overpayment (elect : Bool) (a b c : Nat) :
    let s := apportion elect a b c
    a+s.regularRemaining = b+s.firstApplied+s.excessLeftForCreditOrRefund ∧ s.firstApplied ≤ c := by
  simp only [apportion]; split <;> omega

end TaxLaw.Insurers

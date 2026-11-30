import TaxLaw.PayrollTaxReturns
import TaxLaw.TargetedWorkerEligibility
import TaxLaw.MovingResearchCreditsToPayroll

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

/-- Bases are cents after exemptions other than the annual social
    security cap. OASDI and HI can differ for public employees. -/
structure TaxableService where
  earlierSocial : Nat
  earlierMedical : Nat
  socialNow : Nat
  medicalNow : Nat
  exclusivelyForeignByAgreement : Bool := false
  deriving Repr, ToJson, FromJson

def socialForService (s : TaxableService) :=
  if s.exclusivelyForeignByAgreement then 0 else min s.socialNow (17610000-s.earlierSocial)
def medicalForService (s : TaxableService) :=
  if s.exclusivelyForeignByAgreement then 0 else s.medicalNow

def additionalForService (s : TaxableService) :=
  personalMedicareWithholding (s.earlierMedical+medicalForService s)-
    personalMedicareWithholding s.earlierMedical

def regularForService (s : TaxableService) :=
  payrollPercent (socialForService s) 620+payrollPercent (medicalForService s) 145

structure TipAccount where
  written6053 : Bool
  deemedPaidOn : Date
  estimatedUnderRegulations : Bool
  estimatedCents : Nat
  nonTipWagesAvailableThroughDeadline : Nat
  supplementalCash : List (Date × Nat)
  deriving Repr, ToJson, FromJson

def tipDeadline (t : TipAccount) : Date :=
  if t.estimatedUnderRegulations then ⟨t.deemedPaidOn.year+1,1,30⟩ else
  let next := ISO.afterMonths t.deemedPaidOn 1
  ⟨next.year,next.month,10⟩

def timelyTipFunds (t : TipAccount) :=
  let endDate := (tipDeadline t).stamp
  ((t.supplementalCash.filter (fun z =>
    t.deemedPaidOn.stamp ≤ z.1.stamp && z.1.stamp ≤ endDate)).map Prod.snd).sum

inductive SpecialPayroll where
  | ordinary | reportedTips (a : TipAccount)
  | formerEmployeeGroupTerm | transferredInternational
  deriving Repr, ToJson, FromJson

def tipsLedger : SpecialPayroll → Option TipAccount
  | .reportedTips p => some p
  | _ => none

structure ServiceCollection where
  pay : TaxableService
  kind : SpecialPayroll
  actualMedicalSurchargeCollected : Nat
  employeeLaterPaidForOmission : Nat
  coverageAmountsAndMethodsVerified : Bool
  deriving Repr, ToJson, FromJson

def requiredCollection (q : ServiceCollection) : Option Nat := do
  let s := q.pay
  let regular := regularForService s
  let surcharge := additionalForService s
  let total := regular+surcharge
  guard (q.coverageAmountsAndMethodsVerified && s.socialNow ≤ s.medicalNow &&
    q.actualMedicalSurchargeCollected ≤ surcharge)
  match q.kind with
  | .ordinary => return total
  | .formerEmployeeGroupTerm | .transferredInternational => return 0
  | .reportedTips t =>
    guard (t.deemedPaidOn.valid && t.deemedPaidOn.year == 2025 &&
      t.supplementalCash.all (fun z => z.1.valid))
    if !t.written6053 then return 0
    return min total (t.nonTipWagesAvailableThroughDeadline+timelyTipFunds t)

def tipExample (day : Nat) : ServiceCollection :=
  let account : TipAccount := ⟨true,⟨2025,8,31⟩,false,0,5000,[(⟨2025,9,day⟩,2000)]⟩
  ⟨⟨0,0,100000,100000,false⟩,.reportedTips account,0,0,true⟩

theorem reported_tip_window :
    requiredCollection (tipExample 10) = some 7000 ∧ requiredCollection (tipExample 11) = some 5000 ∧
    regularForService (tipExample 10).pay = 7650 ∧
    requiredCollection {tipExample 10 with kind := .formerEmployeeGroupTerm} = some 0 := by decide +kernel

/-- Cumulative wage ledger through the period claimed on Form 5884-C.
    Each job uses only first-year wages for the exempt function.
    Amounts through earlier periods appear again in the gross award. -/
structure VeteranHiring where
  employees : List StateCreditLaw.JobCredit
  previouslyClaimedNetCents : Nat
  oneClaimEachAndAllEligibleExemptWagesConfirmed : Bool
  deriving Repr, ToJson, FromJson

def exemptVeteranWages (p : StateCreditLaw.JobCredit) :=
  if targetLetter p.target == "B" && StateCreditLaw.admittedWork p then StateCreditLaw.wageRoom p else 0

def earnedVeteranCredit (v : VeteranHiring) :=
  let pool := fun (rate : Nat) =>
    ((v.employees.filter (fun j => StateCreditLaw.workRate j == rate)).map exemptVeteranWages).sum
  Payroll.tax (pool 40) 2600 + Payroll.tax (pool 25) 1625

structure EmployerTaxPeriod where
  periodEnd : Date
  bases : List TaxableService
  exempt501cAnd501a : Bool
  veterans : Option VeteranHiring := none
  researchFiled : Option Date := none
  researchBalanceCents : Nat := 0
  serviceWindowsTaxesAndPriorClaimsVerified : Bool
  deriving Repr, ToJson, FromJson

structure PeriodEmployerClaim where
  social : Nat
  medical : Nat
  exemptRefund : Nat
  exemptRepayment : Nat
  researchAgainstSocial : Nat
  researchAgainstMedical : Nat
  carryResearch : Nat
  deriving DecidableEq, Repr, ToJson

def periodVeteransReady (v : VeteranHiring) (d : Date) :=
  v.oneClaimEachAndAllEligibleExemptWagesConfirmed && v.employees.all (fun j =>
    j.began.valid && j.began.stamp ≥ 20111122 && j.began.stamp ≤ d.stamp &&
    j.netWindowAndWageDefinitionConfirmed && !j.secondFamilyYear &&
    j.wagesUsedPreviously == 0 && j.paidInTrade ≤ j.totalPayThisYear &&
    (j.wagesInWindow.map (·.paid)).sum ≤ j.totalPayThisYear)

def periodEmployerClaim (q : EmployerTaxPeriod) : Option PeriodEmployerClaim := do
  let d := q.periodEnd
  guard (q.serviceWindowsTaxesAndPriorClaimsVerified && d.valid && d.year == 2025 &&
    q.bases.all (fun s => s.socialNow ≤ s.medicalNow) &&
    q.veterans.all (fun v => q.exempt501cAnd501a && periodVeteransReady v d) &&
    q.researchFiled.all (fun f => !q.exempt501cAnd501a && f.valid &&
      [331,630,930,1231].contains (d.month*100+d.day)) &&
    (q.researchFiled.isSome || q.researchBalanceCents == 0))
  let ss := payrollPercent ((q.bases.map socialForService).sum) 620
  let med := payrollPercent ((q.bases.map medicalForService).sum) 145
  let earned := (q.veterans.map earnedVeteranCredit).getD 0
  let earlier := (q.veterans.map (·.previouslyClaimedNetCents)).getD 0
  let ready := q.researchFiled.any (fun f => ExpenseLaw.availableIn ⟨f,d,0,0,0⟩)
  let available := if ready then q.researchBalanceCents else 0
  let used := min available (min 25000000 ss)
  let next := min med (available-used)
  return ⟨ss,med,min ss (earned-earlier),earlier-earned,used,next,q.researchBalanceCents-used-next⟩

def researchEmployer (filed : Date) : EmployerTaxPeriod :=
  let employee : TaxableService := ⟨0,0,5000000,5000000,false⟩
  ⟨⟨2025,6,30⟩,[employee],false,none,some filed,400000,true⟩

def exemptEmployer (hours : Nat) : EmployerTaxPeriod :=
  let basic := researchEmployer ⟨2025,3,31⟩
  let veteran : StateCreditLaw.Veteran := ⟨181,false,false,true,false,false,.atLeastSixMonths,.atLeastSixMonths⟩
  let j := StateCreditLaw.placed ⟨2025,1,1⟩ hours 18000 (.veteran veteran) 28
  {basic with exempt501cAnd501a := true,veterans := some ⟨[j],10000,true⟩,researchFiled := none,researchBalanceCents := 0}

theorem quarter_and_hiring_limits :
    periodEmployerClaim (researchEmployer ⟨2025,3,31⟩) = some ⟨310000,72500,0,0,310000,72500,17500⟩ ∧
    (periodEmployerClaim (researchEmployer ⟨2025,4,1⟩)).map (·.carryResearch) = some 400000 ∧
    (periodEmployerClaim (exemptEmployer 119)).map (·.exemptRepayment) = some 10000 ∧
    (periodEmployerClaim (exemptEmployer 399)).map (·.exemptRefund) = some 217500 ∧
    (periodEmployerClaim (exemptEmployer 400)).map (·.exemptRefund) = some 310000 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw

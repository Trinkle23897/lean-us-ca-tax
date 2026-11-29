import TaxLaw.EquityAndTransmission
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Payroll qualifyingPay Employer licensedCase highRoad employerCredit grant Allowed)

structure Compensation where
  averageWeeklyMinutes : Nat
  subjectToWithholding : Bool
  fullTimeSalary515 : Bool
  paidHours : Nat
  wagesCents : Nat
  coveredHealthChildcareRetirementPension : Nat
  deriving Repr,ToJson,FromJson

def recordPay (c : Compensation) : Payroll :=
   ⟨(c.subjectToWithholding && 35*60≤c.averageWeeklyMinutes) || c.fullTimeSalary515,
      c.paidHours,c.wagesCents,c.coveredHealthChildcareRetirementPension⟩

/-- 2025 periods paid at one representative hourly rate. Under the FTB
    examples fringe benefits help meet the floor but never lift the cap. -/
def admitted2025 (c : Compensation) : Nat := qualifyingPay 1650 (recordPay c)

theorem compensation_interval (c : Compensation) (v : Nat) :
    some (admitted2025 c)=some v ↔
      let gross := c.wagesCents+c.coveredHealthChildcareRetirementPension
      let high := c.paidHours*5775
      Rules.Clauses
        (c.paidHours>0 ∧ ((c.subjectToWithholding ∧ 2100≤c.averageWeeklyMinutes) ∨ c.fullTimeSalary515))
        (gross<c.paidHours*2475 ∨ high<c.wagesCents)
        0 (min high gross) 0 v := by
  unfold admitted2025 qualifyingPay recordPay Rules.Clauses
  simp; grind

structure LicensedYear where
  employer : Employer
  completeRequest : Bool
  statewidePreviouslyReserved : Nat
  taxCapacity : Nat
  deriving Repr,ToJson,FromJson

def employerRecord (x : LicensedYear) :=
   let p := x.employer
   Incentives.licensed p && p.filedReservation.all (·.valid) &&
   x.statewidePreviouslyReserved+p.reserved≤20000000 && p.groupAlreadyApproved≤250000 &&
   p.reserved≤250000 && p.payroll.all (fun c => c.paidHours>0)

def qualifyingEmployer (x : LicensedYear) : Prop :=
   let p := x.employer
   x.completeRequest ∧ p.type10Or12 ∧ p.compensationAndGroupInsurance ∧
   p.eligibleEmployerRetirementBeyondCalSavers ∧ ∃ d, p.filedReservation=some d ∧ d.valid ∧
   p.first.stamp≤d.stamp ∧
    ((p.first.month≤7 ∧ d.month=7 ∧ d.year=p.first.year) ∨
     (p.first.month>7 ∧ civilDay d≤civilDay p.first+30))

theorem calendar_reservation (x : LicensedYear) :
    (x.completeRequest && highRoad x.employer) ↔ qualifyingEmployer x := by
  cases h : x.employer.filedReservation <;>
    simp [h,highRoad,Incentives.reservation,qualifyingEmployer,and_assoc] <;> grind

def taxedCosts (x : LicensedYear) :=
   (x.employer.payroll.map (qualifyingPay 1650)).sum+
   100*(x.employer.safetyServices+x.employer.employeeDevelopment)

def limitedEmployer (x : LicensedYear) :=
   min (min x.employer.reserved (250000-x.employer.groupAlreadyApproved)) ((taxedCosts x+200)/400)

def allowedEmployer (x : LicensedYear) : Option (Allowed × Posting) :=
   if employerRecord x then
      let a := if x.completeRequest then employerCredit x.employer else grant 0 (some 8)
      some (a,post a x.taxCapacity 0)
   else none

theorem tentative_and_earned (x : LicensedYear) (v : Allowed × Posting) :
    allowedEmployer x=some v ↔ employerRecord x ∧
     ∃ n, ((qualifyingEmployer x ∧ n=limitedEmployer x) ∨ (¬qualifyingEmployer x ∧ n=0)) ∧
       v.1=grant n (some 8) n ∧ v.2=⟨min x.taxCapacity n,n-x.taxCapacity,0⟩ := by
  rw [←calendar_reservation]
  cases v
  cases h : x.completeRequest <;> cases q : highRoad x.employer <;>
    simp [h,q,allowedEmployer,employerCredit,Incentives.qualifiedPayCents,limitedEmployer,taxedCosts,
          DRD.ratio,grant,post] <;> grind

theorem within_combined_limit (x : LicensedYear) (h : allowedEmployer x=some y) :
    y.1.earned+x.employer.groupAlreadyApproved≤250000 ∧
    y.1.earned+x.statewidePreviouslyReserved≤20000000 := by
  obtain ⟨ok,n,nlim,aw,_⟩ := (tentative_and_earned x y).mp h
  simp [employerRecord] at ok
  simp [aw,grant,limitedEmployer] at *
  omega

def reservedExample (delay : Bool) : LicensedYear :=
   ⟨licensedCase 2475 delay,true,19950000,13000⟩
end TaxLaw.StateCreditLaw

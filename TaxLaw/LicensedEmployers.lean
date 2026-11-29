import TaxLaw.ContributedCredit

namespace TaxLaw.Incentives
open SourceReading Lean
open California (Date)

/-- Regular hours and eligible fringe benefits measured over a
    comparable compensation period. Use integer cents, no rounding
    near eligibility thresholds. -/
structure Payroll where
  withheldAtLeast35OrFullSalary : Bool
  paidHours : Nat
  wagesCents : Nat
  employerBenefitsCents : Nat
  deriving Repr, ToJson, FromJson

def qualifyingPay (minimumCents : Nat) (p : Payroll) :=
  let measured := p.paidHours*minimumCents
  let pay := p.wagesCents+p.employerBenefitsCents
  if p.withheldAtLeast35OrFullSalary && 0 < measured &&
       3*measured ≤ 2*pay && 2*p.wagesCents ≤ 7*measured then min pay (7*measured/2)
  else 0

theorem examples_ftb :
    qualifyingPay 1550 ⟨true,2080,2100*2080,50000*12⟩ = 4968000 ∧
    qualifyingPay 1550 ⟨true,2080,5000*2080,100000*12⟩ = 5425*2080 ∧
    qualifyingPay 1550 ⟨true,1820,6000*1820,50000*12⟩ = 0 := by decide +kernel

structure Employer where
  first : Date
  filedReservation : Option Date
  type10Or12 : Bool
  compensationAndGroupInsurance : Bool
  eligibleEmployerRetirementBeyondCalSavers : Bool
  equityLicenseFeeWaiverApprovedEvenConditionally : Bool
  reserved : Nat
  groupAlreadyApproved : Nat
  payroll : List Payroll
  safetyServices : Nat
  employeeDevelopment : Nat
  onlyEligibleActivitiesIn2025AndAllApprovalsChecked : Bool
  deriving Repr, ToJson, FromJson

def reservation (x : Employer) :=
  x.filedReservation.any (fun d => d.valid && d.stamp ≥ x.first.stamp &&
    if x.first.month ≤ 7 then d.month == 7 && d.year == x.first.year
    else civilDay d ≤ civilDay x.first+30)

def highRoad (q : Employer) :=
  q.type10Or12 && q.compensationAndGroupInsurance && q.eligibleEmployerRetirementBeyondCalSavers && reservation q
def qualifiedPayCents (q : Employer) := (q.payroll.map (qualifyingPay 1650)).sum

def employerCredit (x : Employer) :=
  let v := qualifiedPayCents x + 100*(x.safetyServices + x.employeeDevelopment)
  let maxAmount := min x.reserved (250000-x.groupAlreadyApproved)
  let n := if highRoad x then min maxAmount (DRD.ratio 1 400 v) else 0
  grant n (some 8) n

def licensed (x : Employer) := x.first.valid2025 && x.onlyEligibleActivitiesIn2025AndAllApprovalsChecked
def equity (q : Employer) := grant (if q.equityLicenseFeeWaiverApprovedEvenConditionally then 10000 else 0) (some 8)

def highWage : Article "CA:17053.64" := ⟨direct licensed employerCredit⟩
def licensedCompany : Article "CA:23664" := ⟨highWage.rule⟩
def licensee : Article "CA:17053.82" := ⟨direct licensed equity⟩
def specifiedLicense : Article "CA:23682" := ⟨licensee.rule⟩

structure Pair where
  reservedTimely : Bool
  eligibleCompensationCents : Nat
  employment : Allowed
  ownership : Allowed
  deriving Repr, ToJson, DecidableEq

def credits (p : Employer) : Except String Pair := do
  if !licensed p || p.filedReservation.any (fun d => !d.valid) || p.reserved > 250000 ||
      p.groupAlreadyApproved > 250000 || p.payroll.any (fun o => o.paidHours == 0) then
    throw "Confirm licenses, applicable dates, 2025 wages, fringe benefits, group allocation, eligibility periods and reservations"
  return ⟨reservation p,qualifiedPayCents p,employerCredit p,equity p⟩

def licensedCase (wage : Nat) (delayed := false) : Employer :=
  ⟨⟨2025,1,1⟩, some (if delayed then ⟨2025,8,1⟩ else ⟨2025,7,31⟩),
    true,true,true,true,50000,0,[⟨true,2000,wage*2000,800000⟩],12000,8000,true⟩

theorem independent_credit (p : Employer) (d : Option Date) :
    equity {p with filedReservation := d} = equity p := rfl

structure Transmission where
  year : Nat
  eligibleApprovedParticipatingParty : Bool
  expensesAuthorized : Nat
  qualifiedWages : Nat

def transmission (p : Transmission) :=
  let taken := min 100000000 (p.expensesAuthorized+p.qualifiedWages)
  (grant (DRD.ratio 1 5 taken) (some 8) taken, "noEquityReturnOnCreditedPortion")
def electricProject (p : Transmission) := p.eligibleApprovedParticipatingParty && 2026 ≤ p.year && p.year < 2036
def powerLine : Article "CA:17053.40" := ⟨direct electricProject transmission⟩
def electricity : Article "CA:23640" := ⟨powerLine.rule⟩

theorem future_only (p : Transmission) (h : p.year = 2025) :
    electricProject p = false := by simp [electricProject,h]

end TaxLaw.Incentives

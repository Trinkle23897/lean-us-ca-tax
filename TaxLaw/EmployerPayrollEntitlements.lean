import TaxLaw.TipsByEmployeeMonth

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure DutyPeriod where
  priorConsecutiveEmploymentDays : Nat
  activeUniformedDays : Nat
  wageReplacement2025 : Nat
  deriving Repr, ToJson, FromJson

def wageReplacement (p : DutyPeriod) :=
  if 91 ≤ p.priorConsecutiveEmploymentDays && 30 < p.activeUniformedDays then
    p.wageReplacement2025 else 0

structure DutyEmployee where
  employee : Nat
  periods : List DutyPeriod
  otherwiseAllowableCompensationCredit : Nat
  deriving Repr, ToJson, FromJson

-- One $20,000 limit per employee, even across different active duty periods.
def differentialBase (e : DutyEmployee) := min 20000 (e.periods.map wageReplacement).sum
def coordinatedFifths (e : DutyEmployee) :=
  5*e.otherwiseAllowableCompensationCredit - differentialBase e

theorem differential_limit_and_offset (e : DutyEmployee) :
    differentialBase e ≤ 5*4000 ∧
    coordinatedFifths e + min (5*e.otherwiseAllowableCompensationCredit) (differentialBase e) =
      5*e.otherwiseAllowableCompensationCredit := by
  unfold coordinatedFifths differentialBase
  omega

inductive Allocation52 where
  | direct
  | exemptNon521
  | incomeShare (allocated total : Nat)
  | regulatedCompanyTrustOrCooperative
  deriving Repr, DecidableEq, ToJson, FromJson

def allocatedCredit (a : Allocation52) (n d : Nat) : CreditEffect :=
  match a with
  | .direct => .fractionalDollars n d
  | .exemptNon521 => .dollars 0
  | .incomeShare k total => if total = 0 || total < k then
      .review "Check allocable estate or trust income."
    else .fractionalDollars (k*n) (d*total)
  | .regulatedCompanyTrustOrCooperative => .review "Apply regulations under §52(e) for RICs, REITs and cooperatives."

structure DutyYear where
  employees : List DutyEmployee
  group414AndDisjointPaymentsConfirmed : Bool
  /-- Number of taxable years elapsed since the last year under a qualifying
      final district-court order, judgment or process under 38 USC 4323. -/
  yearsSinceOrder : Option Nat
  allocation : Allocation52
  deriving Repr, ToJson, FromJson

def dutyBlocked (y : DutyYear) := y.yearsSinceOrder.any (· ≤ 2)
def dutyKnown (y : DutyYear) :=
  y.group414AndDisjointPaymentsConfirmed && decide (y.employees.map DutyEmployee.employee).Nodup
def militaryBase (y : DutyYear) := (y.employees.map differentialBase).sum

def dutyRows (y : DutyYear) : CreditRows :=
  let ok := dutyKnown y
  let bar := dutyBlocked y
  let active := ok && !bar
  let base := militaryBase y
  [[clause ok bar (.fractionalDollars base 5),
    clause (¬ok) False (.review "Confirm the aggregated employer, unique employees and compensation overlap.")],
   [note active "Determine employee eligibility for each covered period."],
   [money active base, note active "Active service exceeding 30 days. Annual ceiling of $20,000 per employee."],
   [note (active && y.employees.any (fun e => e.periods.any (·.priorConsecutiveEmploymentDays ≥ 91)))
       "Consecutive 91-day employment period immediately before the paid period."],
   [note ok "Aggregate employers under §414(b), (c), (m) and (o)."],
   [fractional active (y.employees.map coordinatedFifths).sum 5,
    note active "Remaining other compensation credits after the per-employee reduction."],
   [money bar 0],
   [note (y.yearsSinceOrder == some 0) "Barred during the year of the qualifying final court process."],
   [note (bar && y.yearsSinceOrder != some 0) "Barred for the next two taxable years."],
   [clause active False (allocatedCredit y.allocation base 5),
    note active "Exemption, apportionment and special entity rules before the §38(c) limit."]]

def reserveDuty (elapsed : Nat) : DutyYear :=
  ⟨[⟨1,[⟨91,31,15000⟩,⟨93,42,9000⟩],5000⟩, ⟨2,[⟨90,55,10000⟩],1500⟩],true,some elapsed,.direct⟩

theorem differential_wage_boundaries :
    wageReplacement ⟨91,30,10200⟩ = 0 ∧ wageReplacement ⟨91,31,10200⟩ = 10200 ∧
    militaryBase (reserveDuty 3) = 20000 ∧
    dutyBlocked (reserveDuty 2) ∧ dutyBlocked (reserveDuty 3) = false := by decide +kernel

inductive PayrollCredits where
  | employerTipTax (facts : TipYear)
  | differentialWages (facts : DutyYear)
  deriving Repr, ToJson, FromJson

def payrollPlan : PayrollCredits → Plan CreditEffect
  | .employerTipTax t => ⟨"US:45B",tipRows t⟩
  | .differentialWages w => ⟨"US:45P",dutyRows w⟩

abbrev employerPayrollRule := readPlan payrollPlan
theorem employerPayroll_cases (k : String) (x : PayrollCredits) (v : Judgments CreditEffect) :
    resolve (employerPayrollRule k) x = some v ↔ permits (employerPayrollRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw

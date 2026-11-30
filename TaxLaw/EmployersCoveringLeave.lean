import TaxLaw.FacilityCreditAndRecapture

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- A constant-rate policy for each employee. Include even eligible
    employees who did not take leave in the policy-coverage tests.
    Duration is in hundredths of weeks, money in whole dollars except
    for the prior compensation threshold. -/
structure CoveredLeave where
  flsaEmployee : Bool
  monthsEmployed : Nat
  priorCompensationCents : Nat
  customaryHours : Nat
  expectedHours : Nat
  equivalentFullTimeHours : Nat
  equivalentFullTimePaidLeave : Nat
  paidLeaveAvailable : Nat
  statePaidOrRequiredLeave : Nat
  voluntaryReplacementRateBps : Nat
  lacksTitleIFmlaProtection : Bool
  designatedFmlaUseOnly : Bool
  nonHourlyPay : Bool
  wages3306FirstTwelveWeeks : Nat
  statePaidOrRequiredWages : Nat
  countedByOtherCredits : Nat
  normalPayForEligibleHours : Nat
  deriving Repr, ToJson, FromJson

def qualifyingEmployee (a : CoveredLeave) :=
  a.flsaEmployee && a.monthsEmployed ≥ 12 && a.priorCompensationCents ≤ 9300000
def partTime (a : CoveredLeave) := decide (a.customaryHours < 30)
def voluntaryLeave (a : CoveredLeave) := a.paidLeaveAvailable - a.statePaidOrRequiredLeave
def sufficientLeave (a : CoveredLeave) :=
  if partTime a then
    a.equivalentFullTimeHours > 0 && a.equivalentFullTimePaidLeave ≥ 200 &&
    voluntaryLeave a * a.equivalentFullTimeHours ≥ a.expectedHours * a.equivalentFullTimePaidLeave
  else decide (voluntaryLeave a ≥ 200)
def voluntaryBase (a : CoveredLeave) :=
  min a.normalPayForEligibleHours
    (a.wages3306FirstTwelveWeeks - a.statePaidOrRequiredWages - a.countedByOtherCredits)
def leaveWeight (a : CoveredLeave) :=
  if qualifyingEmployee a && a.designatedFmlaUseOnly && a.voluntaryReplacementRateBps ≥ 5000 then
    voluntaryBase a * min 10000 a.voluntaryReplacementRateBps else 0

theorem no_mandate_credit (a : CoveredLeave) (state : a.wages3306FirstTwelveWeeks ≤ a.statePaidOrRequiredWages) :
    leaveWeight a = 0 := by
  have zero : voluntaryBase a = 0 := by unfold voluntaryBase; omega
  simp [leaveWeight,zero]

structure FamilyLeavePolicy where
  tracksAllEmployeesOnceAndAggregatesApplicableEmployers : Bool
  writtenPolicyInForce : Bool
  noninterference : Bool
  noDischargeOrDiscrimination : Bool
  electOut : Bool
  qualifyingLeaveRatesAndAnnualTwelveWeekAmountsConfirmed : Bool
  employees : List CoveredLeave
  deriving Repr, ToJson, FromJson

def requiredEmployees (q : FamilyLeavePolicy) := q.employees.filter qualifyingEmployee
def addedEmployer (q : FamilyLeavePolicy) := (requiredEmployees q).any (·.lacksTitleIFmlaProtection)
def leaveKnown (q : FamilyLeavePolicy) :=
  q.tracksAllEmployeesOnceAndAggregatesApplicableEmployers &&
    q.qualifyingLeaveRatesAndAnnualTwelveWeekAmountsConfirmed &&
    q.employees.all (fun a => a.statePaidOrRequiredLeave ≤ a.paidLeaveAvailable &&
      a.statePaidOrRequiredWages+a.countedByOtherCredits ≤ a.wages3306FirstTwelveWeeks)
def writtenCoverage (q : FamilyLeavePolicy) :=
  q.writtenPolicyInForce &&
    (requiredEmployees q).all (fun a => sufficientLeave a && a.voluntaryReplacementRateBps ≥ 5000) &&
    (!addedEmployer q || (q.noninterference && q.noDischargeOrDiscrimination))
def leaveCredit (q : FamilyLeavePolicy) :=
  if leaveKnown q && writtenCoverage q && !q.electOut then (q.employees.map leaveWeight).sum else 0

theorem coverage_before_payment (q : FamilyLeavePolicy) (added : addedEmployer q)
    (missing : ¬q.noninterference ∨ ¬q.noDischargeOrDiscrimination) : leaveCredit q = 0 := by
  rcases missing with h | h <;> simp [leaveCredit,writtenCoverage,added,h]

def leaveRows (q : FamilyLeavePolicy) : CreditRows :=
  let known := leaveKnown q
  let ok := known && writtenCoverage q && !q.electOut
  let eligible := requiredEmployees q
  let has := fun (f : CoveredLeave → Bool) => known && eligible.any f
  let added := addedEmployer q
  let later := fun (s : String) => [clause known True (CreditEffect.instruction s)]
  let wages := ((eligible.filter (·.designatedFmlaUseOnly)).map voluntaryBase).sum
  [[clause (known ∧ writtenCoverage q) q.electOut (.fractionalDollars (leaveCredit q) 40000),
    clause (!known && !q.electOut) False (.review "Confirm controlled-group coverage, rate categories, 12-week limits and overlapping payments.")],
   [money ok wages],
   later "Insurance premium election starts after 2025.",
   [note ok "12.5% at half pay, rising by 0.25 percentage points per point to 25% at full pay."],
   later "Premium percentage independent of actual leave when the new election applies.",
   [note ok "Limit wages to normal hourly pay times hours of eligible leave."],
   [note (has (·.nonHourlyPay)) "Prorate nonhourly compensation to an hourly rate."],
   [note ok "Use no more than twelve weeks of leave per employee."],
   [note known "Employer tests apply to the written policy."],
   [note (known && writtenCoverage q) "Eligible employer."],
   [note known "Test coverage for every qualifying employee."],
   [note (has (fun a => !partTime a && sufficientLeave a)) "Full-time coverage of at least two weeks."],
   [note (has (fun a => partTime a && sufficientLeave a)) "Proportionate part-time coverage."],
   [note (has partTime) "Numerator is expected weekly hours."],
   [note (has partTime) "Denominator is equivalent full-time hours."],
   [note ok "At least 50% of usual wages from voluntary employer-paid leave."],
   [note (known && added) "Written noninterference and nondiscrimination protections required."],
   [note (added && q.noninterference) "No interference, restraint or denial."],
   [note (added && q.noDischargeOrDiscrimination) "No discharge or discrimination for opposing prohibited practices."],
   [note known "Apply added employee and employer definitions."],
   [note added "At least one qualifying employee lacks Title I FMLA coverage."],
   [note added "Added employer regardless of own FMLA coverage."],
   [note known "Apply the 2025 related-employer rules."],
   later "2026 business-reason exception requires Treasury acceptance.",
   later "A separate line of business, job class, wage rate or state rule alone is insufficient.",
   [note known "Identify state and local paid or required leave."],
   [note known "Disregard state and local amounts when testing 2025 minimum coverage."],
   [money known (eligible.map CoveredLeave.statePaidOrRequiredWages).sum,
    note known "Exclude from the credit base."],
   [note (known && !writtenCoverage q) "Ineligibility or recapture, without additional consequence under this subsection."],
   [clause known False (.count eligible.length)],
   [note known "One year of employment. The six-month election starts after 2025."],
   [money known 93000],
   later "The 20-hour minimum applies only after 2025.",
   [note (has (·.designatedFmlaUseOnly)) "Designated §102(a)(1)(A)–(E) or (3) FMLA purpose."],
   [note (has (fun a => !a.designatedFmlaUseOnly)) "General vacation, personal or sick leave excluded."],
   [note known "Use §102(d)(2) meanings for general leave."],
   [note true "Provide employee and employer data required for Treasury determination."],
   [money known (eligible.map CoveredLeave.countedByOtherCredits).sum,
    note known "Uncapped §3306(b) wages less overlap with other credits."],
   [note q.electOut "Employer elected out for the year."],
   [note q.electOut "Apply §51(j)(2) and (3) timing and revocation procedures."]]

def partTimer (paid : Nat) : FamilyLeavePolicy :=
  let a := CoveredLeave.mk true 12 9300000 20 20 40 400 paid 100 7500
    true true false 3000 900 100 2500
  ⟨true,true,true,true,false,true,[a]⟩

theorem mandated_time_does_not_fill_the_gap :
    leaveCredit (partTimer 300) = 375*40000 ∧ leaveCredit (partTimer 299) = 0 ∧
    leaveCredit {(partTimer 300) with noninterference := false} = 0 := by decide +kernel

inductive FamilyBusiness where
  | employerChildcare (facts : EmployerCare)
  | paidFamilyLeave (facts : FamilyLeavePolicy)
  deriving Repr, ToJson, FromJson
def carePlan : FamilyBusiness → Plan CreditEffect
  | .employerChildcare x => ⟨"US:45F",careRows x⟩
  | .paidFamilyLeave x => ⟨"US:45S",leaveRows x⟩

abbrev employerCareRule := readPlan carePlan
theorem employerCare_cases (k : String) (x : FamilyBusiness) (v : Judgments CreditEffect) :
    resolve (employerCareRule k) x = some v ↔ permits (employerCareRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw

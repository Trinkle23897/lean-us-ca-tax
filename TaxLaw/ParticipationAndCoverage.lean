import TaxLaw.OpeningRothAccounts
import TaxLaw.ProfitSharing
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Coverage)

/-- Counts refer to the employees tested after statutory exclusions
    and aggregations. Return no result for impossible counts. -/
def coverageRatio (x : Coverage) :=
  if x.highBenefiting > x.highCompensated || x.othersBenefiting > x.otherEmployees then none
  else some (EmployeePlan.broadCoverage x)

theorem alternative_benefit_tests (x : Coverage) (v : Bool) :
    coverageRatio x = some v ↔
      x.highBenefiting ≤ x.highCompensated ∧ x.othersBenefiting ≤ x.otherEmployees ∧
      (v ↔ 7*x.otherEmployees ≤ 10*x.othersBenefiting ∨
         (0 < x.highCompensated ∧ 7*x.highBenefiting*x.otherEmployees ≤ 10*x.othersBenefiting*x.highCompensated) ∨
         (x.nondiscriminatoryClass ∧ 7*x.averageBenefitHighBP ≤ 10*x.averageBenefitOthersBP)) := by
  cases v <;> simp [coverageRatio,EmployeePlan.broadCoverage] <;> grind

structure Waiting where
  age : Nat
  creditedYears : Nat
  immediateVestingAfterTwo : Bool
  exclusiveSchoolExemptAndImmediateAfterOne : Bool
  deriving Repr, ToJson, FromJson

def served (q : Waiting) := EmployeePlan.ordinaryWait q.age q.creditedYears
    q.immediateVestingAfterTwo q.exclusiveSchoolExemptAndImmediateAfterOne

theorem school_or_full_vesting (q : Waiting) (v : Bool) :
    some (served q) = some v ↔
    (v ↔ 21 ≤ q.age ∧ 1 ≤ q.creditedYears ∧ (q.immediateVestingAfterTwo → 2 ≤ q.creditedYears) ∧
       (q.exclusiveSchoolExemptAndImmediateAfterOne → ¬q.immediateVestingAfterTwo → 26 ≤ q.age)) := by
  simp [served,EmployeePlan.ordinaryWait]
  grind

/-- §401(k)(15)(C) exception affects the consecutive period route.
    The 1000-hour year counts and dates are those determined under
    the general service-credit rules. The school age exception is
    disjoint from the ordinary 21-year-old case modeled here. -/
structure ServiceHours where
  turned21ByApplicablePeriod : Bool
  yearsOfService : Nat
  hoursFirst : Nat
  hoursSecond : Nat
  exceptedFromPartTimeRule410b3 : Bool
  deriving Repr, ToJson, FromJson

def canEnter (q : ServiceHours) :=
  EmployeePlan.employeeEligible q.turned21ByApplicablePeriod q.yearsOfService
     (if q.exceptedFromPartTimeRule410b3 then 0 else q.hoursFirst) q.hoursSecond

theorem full_or_part_time (q : ServiceHours) (v : Bool) :
    some (canEnter q) = some v ↔
    (v ↔ q.turned21ByApplicablePeriod ∧ (1 ≤ q.yearsOfService ∨
       (¬q.exceptedFromPartTimeRule410b3 ∧ min q.hoursFirst q.hoursSecond ≥ 500))) := by
  cases v <;> cases h:q.exceptedFromPartTimeRule410b3 <;>
    simp [EmployeePlan.employeeEligible,canEnter,h] <;> grind

structure EnrollmentChoice where
  plan : EmployeePlan.Enrollment
  completedParticipationYears : Nat
  employeeSpecificElection : Option Nat
  applicabilityDatesAndTermsVerified : Bool
  deriving Repr, ToJson, FromJson

inductive Automatic where
  | outside | failsTaxQualification | percent (n : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

def autoEnroll (q : EnrollmentChoice) : Option Automatic :=
  if !q.applicabilityDatesAndTermsVerified || q.employeeSpecificElection.any (· > 100) then none
  else
    let p := q.plan
    if !EmployeePlan.mandated p then some .outside
    else some ((EmployeePlan.automaticRate p q.completedParticipationYears q.employeeSpecificElection).map
      Automatic.percent |>.getD .failsTaxQualification)

def AutoApplies (x : EmployeePlan.Enrollment) :=
  x.subject401kOrSalary403b ∧ 2025 ≤ x.planYearStart.year ∧ ¬x.simpleGovernmentOrChurch ∧
   (20221229 ≤ x.planEstablished.stamp ∨ ∃ d, x.joinedMultiEmployer = some d ∧ d.stamp > 20221229) ∧
   (ISO.afterMonths x.businessAndPredecessorsSince 36).stamp ≤ x.planYearStart.stamp ∧
   ∃ d, x.firstYearEndNormallyOverTen = some d ∧ (ISO.afterMonths d 12).stamp ≤ x.planYearStart.stamp

theorem old_plan_and_adopting_employer (p : EmployeePlan.Enrollment) :
    EmployeePlan.mandated p ↔ AutoApplies p := by
  cases e:p.joinedMultiEmployer <;> cases d:p.firstYearEndNormallyOverTen <;>
    simp [EmployeePlan.mandated,EmployeePlan.earlierPlan,EmployeePlan.oldAndLarge,AutoApplies,d,e] <;> grind

def RequiredRate (q : EnrollmentChoice) (v : Automatic) :=
  q.applicabilityDatesAndTermsVerified ∧ (∀ n, q.employeeSpecificElection = some n → n ≤ 100) ∧
  match v with
  | .outside => ¬AutoApplies q.plan
  | .failsTaxQualification => AutoApplies q.plan ∧ ¬EmployeePlan.terms q.plan
  | .percent n => AutoApplies q.plan ∧ EmployeePlan.terms q.plan ∧
      (q.employeeSpecificElection = some n ∨
       (q.employeeSpecificElection = none ∧ n = min q.plan.maximumPercent
              (q.plan.uniformInitialPercent+q.completedParticipationYears)))

theorem election_precedes_increase (q : EnrollmentChoice) (v : Automatic) :
    autoEnroll q = some v ↔ RequiredRate q v := by
  cases v <;> cases e:q.employeeSpecificElection <;>
    simp [autoEnroll,RequiredRate,←old_plan_and_adopting_employer,EmployeePlan.automaticRate,
      EmployeePlan.normalRate,e] <;> grind

def didJoin (after : Bool) : EnrollmentChoice :=
  ⟨(if after then EmployeePlan.newAdopter 500 0 else EmployeePlan.previousPlan).automaticPlan,
     0,some 0,true⟩
end TaxLaw.RetirementLaw

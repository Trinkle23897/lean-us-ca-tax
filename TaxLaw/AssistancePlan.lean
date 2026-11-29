import TaxLaw.PlanNotice
import TaxLaw.PlanEntry
namespace TaxLaw.JointCondition
open Lean
open PersonalCredit
open TaxCode.Individual (Filing)
def assistanceCap (year : Nat) (careCode : Filing) :=
  let maximum := if year == 2021 then 10500 else if year ≥ 2026 then 7500 else 5000
  if careCode == .mfs then maximum/2 else maximum

theorem benefit_years (f : Filing) :
    assistanceCap 2025 f = benefitLimit f ∧
    assistanceCap 2021 .mfs = 5250 ∧ assistanceCap 2026 .mfs = 3750 ∧
    assistanceCap 2026 .mfj = 7500 := by cases f <;> decide

theorem plan_exception (w : Identity) :
    infoAllowed w = false ↔ !w.reasonableDueDiligenceEstablished ∧
      preview planInformation
        [(39,w.fullNameAndAddress && w.correctNumber),
         (40,w.fullNameAndAddress && w.recognized501c3AndExempt501a)] = some .trueOnly := by
  apply_list planInformation
  simp [infoAllowed]; grind

-- Amounts refer to one program for the §129(d)(4) concentration
-- test, all plans for §129(d)(8). The two ownership standards
-- differ. The attribution and average-testing populations must
-- already include controlled employers. No personal IDs allowed.
structure Employee where
  ownership414qMaximumBPLastTwoYears : Nat
  compensation2024 : Nat
  topFifthInLookback : Bool
  maxShareBP1563DEExcept3COrParallelRulesForSelfSpouseDependent : Nat
  thisPlanTotal : Nat
  allPlanBenefits : Nat
  age21AndYear410a3OrIncludible410b4 : Bool
  outsideProgramAndBargainedGoodFaithUnit : Bool
  compensationForReductionTest : Nat
  deriving Repr, ToJson, FromJson

structure Program where
  separateWrittenEmployerExclusiveServicePlan : Bool
  noticeAndTermsToEligible : Bool
  writtenAnnualAmountsFurnishedByJanuary31OrAdjustedDeadline : Bool
  contributionsNotDiscriminatoryApartFromUse : Bool
  secretaryApprovedClassificationIgnoringExcludedEmployeesAndUse : Bool
  funded : Bool
  electiveTopFifth : Bool
  salaryReductionsOnly : Bool
  disregardUnder25000ForAverage : Bool
  employees : List Employee
  attributionPopulationAndAllDollarCountsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def highly (p : Program) (e : Employee) :=
  EmployeePlan.highPay e.ownership414qMaximumBPLastTwoYears e.compensation2024
    p.electiveTopFifth e.topFifthInLookback

def testedClass (e : Employee) :=
  e.age21AndYear410a3OrIncludible410b4 && !e.outsideProgramAndBargainedGoodFaithUnit

def population (p : Program) (high : Bool) :=
  p.employees.filter fun e => testedClass e &&
    !(p.salaryReductionsOnly && p.disregardUnder25000ForAverage && e.compensationForReductionTest < 25000) &&
    highly p e == high

def concentration (p : Program) :=
  let owners := p.employees.filter (fun e =>
    e.maxShareBP1563DEExcept3COrParallelRulesForSelfSpouseDependent > 500)
  ((owners.map Employee.thisPlanTotal).sum,(p.employees.map Employee.thisPlanTotal).sum)

def comparison (p : Program) :=
  let low := population p false
  let high := population p true
  ((low.map Employee.allPlanBenefits).sum * high.length,
    (high.map Employee.allPlanBenefits).sum * low.length)

def qualifies (p : Program) (e : Employee) :=
  p.separateWrittenEmployerExclusiveServicePlan && (!highly p e ||
    (p.noticeAndTermsToEligible && p.writtenAnnualAmountsFurnishedByJanuary31OrAdjustedDeadline &&
     p.contributionsNotDiscriminatoryApartFromUse &&
     p.secretaryApprovedClassificationIgnoringExcludedEmployeesAndUse &&
     4*(concentration p).1 ≤ (concentration p).2 &&
     55*(comparison p).2 ≤ 100*(comparison p).1))

theorem plan_failure (p : Program) (e : Employee) (qualifiedForm : p.separateWrittenEmployerExclusiveServicePlan)
    (fail : 4*(concentration p).1 > (concentration p).2 ∨
      100*(comparison p).1 < 55*(comparison p).2) :
    qualifies p e ↔ !highly p e := by simp [qualifies,qualifiedForm]; omega

theorem neutral_funding (p : Program) (e : Employee) (b : Bool) :
    qualifies {p with funded := b} e = qualifies p e := rfl

theorem avg_population (p : Program) (e : Employee) (high : Bool) :
    e ∈ population p high ↔ e ∈ p.employees ∧ testedClass e ∧
     (p.salaryReductionsOnly → p.disregardUnder25000ForAverage → 25000 ≤ e.compensationForReductionTest) ∧
     highly p e = high := by simp [population]; grind

def reviewProgram (p : Program) (e : Employee) :=
  !p.attributionPopulationAndAllDollarCountsConfirmed ||
   (p.disregardUnder25000ForAverage && !p.salaryReductionsOnly) ||
   p.employees.any (fun x => x.allPlanBenefits < x.thisPlanTotal ||
       x.ownership414qMaximumBPLastTwoYears > 10000 ||
       x.maxShareBP1563DEExcept3COrParallelRulesForSelfSpouseDependent > 10000) ||
   (highly p e && ((population p false).isEmpty || (population p true).isEmpty))

-- §§129(e)(3),(4),(8). Classification and facility FMV do not
-- themselves establish benefit eligibility or exclude amounts.
inductive Employer where | employer | self | partnership
  deriving DecidableEq

def employer (self401c1 wholeBusiness partner : Bool) :=
  if self401c1 && wholeBusiness then Employer.self
  else if self401c1 && partner then .partnership else .employer

def onsite (sessionsWithUnitFairValue : List (Nat × Nat)) (regulatoryException : Option Nat) :=
  regulatoryException.getD ((sessionsWithUnitFairValue.map (fun (n,c) => n*c)).sum)

theorem onsite_value (n v : Nat) (xs : List (Nat × Nat)) :
    employer true true false = .self ∧ employer true false true = .partnership ∧
    onsite ((n,v)::xs) none = n*v + onsite xs none ∧
    (∀ other, onsite ((n,v)::xs) (some other) = other) := by simp [employer,onsite]
end TaxLaw.JointCondition

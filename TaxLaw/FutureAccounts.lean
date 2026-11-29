import TaxLaw.CommunityExclusions

namespace TaxLaw.Redress
open SourceReading

/-- Calendar-year branch. Only contributions separately admitted
    under §530A. The program limit is per employee, not per account. -/
structure EmployerPlan where
  year : Nat
  date : Date
  writtenEmployeeOnlyMeets129Tests : Bool
  admissibleForEmployeeOrDependent : Bool
  previouslyExcluded : Nat
  payment : Nat
  indexingNumerator : Nat
  indexingDenominator : Nat

def limit (x : EmployerPlan) :=
  2500 + (if x.year < 2028 then 0 else 100 * (25*x.indexingNumerator / x.indexingDenominator))
def opened (y : Nat) (date : Date) :=
  date.valid && y == date.year && y ≥ 2026 && date.stamp ≥ 20260704

def sponsored (x : EmployerPlan) :=
  opened x.year x.date && x.writtenEmployeeOnlyMeets129Tests && x.admissibleForEmployeeOrDependent &&
  (x.year < 2028 || x.indexingDenominator > 0) && x.previouslyExcluded ≤ limit x

def employerAmount (x : EmployerPlan) := min x.payment (limit x - x.previouslyExcluded)

theorem shared_limit (x : EmployerPlan) (s : sponsored x = true) :
    employerAmount x + x.previouslyExcluded ≤ limit x := by
  simp only [sponsored,Bool.and_eq_true,decide_eq_true_eq] at s
  unfold employerAmount; omega

inductive Class
  | all | states | birthYears | designatedArea (residentsWithAccounts : Nat)

structure General where
  year : Nat
  date : Date
  secretaryFromEligibleFunder : Bool
  matchingAccountUnder18AtYearEnd : Bool
  group : Class
  count : Nat
  fundingCents : Nat
  paymentCents : Nat

def specific : Class → Bool
  | .designatedArea n => n ≥ 5000
  | _ => true

def general (x : General) :=
  opened x.year x.date && x.secretaryFromEligibleFunder && x.matchingAccountUnder18AtYearEnd &&
  specific x.group && x.count > 0 && x.paymentCents*x.count == x.fundingCents

structure Scholarship where
  received : Date
  taxYearEnd : Date
  individualOrDependent : Bool
  eligibleStudentGrantorAndExpense25F : Bool
  value : Nat

def school (x : Scholarship) :=
  x.received.valid && x.taxYearEnd.valid && x.received.year > 2026 &&
  x.taxYearEnd.year > 2026 && x.received.stamp ≤ x.taxYearEnd.stamp &&
  x.individualOrDependent && x.eligibleStudentGrantorAndExpense25F

theorem future_only (x : EmployerPlan) (y : General) (z : Scholarship)
    (e : x.year = 2025) (g : y.year = 2025) (s : z.taxYearEnd.year = 2025) :
    sponsored x = false ∧ general y = false ∧ school z = false := by
  simp [sponsored,general,opened,school,e,g,s]

def employer : Article "US:128" := ⟨direct sponsored employerAmount⟩
def caEmployer : Article "CA:17151.1" := ⟨employer.rule⟩
def funded : Article "US:139J" := ⟨direct general General.paymentCents⟩
def caFunded : Article "CA:17151.2" := ⟨funded.rule⟩
def student : Article "US:139K" := ⟨direct school Scholarship.value⟩

end TaxLaw.Redress

import TaxLaw.SourceReading
import TaxLaw.PensionEvents

namespace TaxLaw.Savings
open SourceReading Lean

/-- One reconciled 1099-Q/year. Eligible expenses net of assistance,
    refunds, double counting against other accounts and §25A credits. -/
structure Expenses where
  higherEducation : Nat := 0
  registeredApprenticeship : Nat := 0
  eligibleLoanThisPerson : Nat := 0
  lifetimeLoanUsedForThisPerson : Nat := 0
  k12Tuition : Nat := 0
  k12OtherNew : Nat := 0
  k12UsedOtherPlans : Nat := 0
  newCredentialing : Nat := 0
  deriving Repr, FromJson, ToJson

def allowed (ca : Bool) (date : Date) (e : Expenses) :=
  let base := e.higherEducation + e.registeredApprenticeship +
    min e.eligibleLoanThisPerson (10000-e.lifetimeLoanUsedForThisPerson)
  if ca then base else
  let new := date.stamp > 20250704
  base + min (10000-e.k12UsedOtherPlans) (e.k12Tuition + if new then e.k12OtherNew else 0) +
      if new then e.newCredentialing else 0

theorem expansion (d : Date) (e : Expenses) : allowed true d e ≤ allowed false d e := by
  simp only [allowed,Bool.false_eq_true,↓reduceIte]; omega

inductive Exception
  | none | death | disability | scholarship | academy | solelyCreditAllocation
  deriving DecidableEq, Repr, FromJson, ToJson

structure Facts where
  date : Date
  total : Nat
  earnings : Nat
  exception : Exception
  /-- Dollars of otherwise nonqualified distribution traceable
      to this exception, already limited to the statutory amount. -/
  allocatedUS : Nat := 0
  allocatedCA : Nat := 0
  deriving Repr, FromJson, ToJson

def rounded (n d : Nat) := (n+d/2)/d
def taxFree (x : Facts) (q : Nat) :=
  min x.earnings (rounded (x.earnings * min x.total q) x.total)

structure Charge where
  qualifying : Nat
  capitalReturned : Nat
  exemptEarnings : Nat
  taxableEarnings : Nat
  subjectToIncrease : Nat
  additionalTax : Nat
  deriving DecidableEq, Repr, ToJson

def relief (ca : Bool) (x : Facts) :=
  if x.exception == .none then 0
  else if x.exception == .death || x.exception == .disability then x.total
  else if ca then x.allocatedCA else x.allocatedUS
def charge (ca : Bool) (x : Facts) (q : Nat) : Charge :=
  let free := taxFree x q
  let income := x.earnings-free
  let exposed := min income (x.earnings-taxFree x (q+relief ca x))
  ⟨min q x.total,x.total-x.earnings,free,income,exposed,rounded exposed (if ca then 40 else 10)⟩

theorem principal_untaxed (ca : Bool) (x : Facts) (q : Nat) (h : x.earnings ≤ x.total) :
    let p := charge ca x q
    p.capitalReturned + p.exemptEarnings + p.taxableEarnings = x.total ∧
      p.subjectToIncrease ≤ p.taxableEarnings := by
  simp only [charge,taxFree]; omega

def factsOk (x : Facts) :=
  x.date.valid2025 && x.total > 0 && x.earnings ≤ x.total &&
  x.allocatedUS ≤ x.total && x.allocatedCA ≤ x.total &&
  (if [.none,.death,.disability].contains x.exception then x.allocatedUS+x.allocatedCA == 0 else true)

inductive Transfer where
  | education (x : Facts) (e : Expenses)
  | roth (s : Pension.School) (annualRoom : Nat)

def valid : Transfer → Bool
  | .education x e => factsOk x && e.k12UsedOtherPlans ≤ 10000 &&
      e.lifetimeLoanUsedForThisPerson ≤ 10000
  | .roth s a => s.paid.valid2025 && s.amount > 0 && s.earnings ≤ s.amount &&
      Pension.cap s a == s.amount

def college (ca : Bool) : Transfer → Charge
  | .education x e => charge ca x (allowed ca x.date e)
  | .roth s a => charge ca ⟨s.paid,s.amount,s.earnings,.none,0,0⟩
      (if ca then 0 else Pension.cap s a)

def tuition (ca : Bool) := direct valid (college ca)
def scholarShare : Article "CA:17140" := ⟨tuition true⟩
def statePlan : Article "CA:17140.3" := ⟨tuition true⟩
/-- §24306(d) imports §529(c),(e). Do not infer a corporate
    penalty rate from the individual additional tax. -/
def corporatePlan : Article "CA:24306" :=
  ⟨direct valid (fun p => (college true p).taxableEarnings)⟩

structure ABLE where
  holderQualifiesUnderCertificationOrBenefits : Bool
  ageAtOnset : Nat
  year : Nat
  singleAccount : Bool
  qualifiedDisabilityExpenses : Nat
  annual : Facts
  deriving Repr, FromJson, ToJson

def onset (year age : Nat) := decide (age < if year < 2026 then 26 else 46)
def admissible (x : ABLE) :=
  x.holderQualifiesUnderCertificationOrBenefits && x.singleAccount && onset x.year x.ageAtOnset &&
  x.year == x.annual.date.year && factsOk x.annual && [.none,.death].contains x.annual.exception

theorem able_transition (age : Nat) :
    (onset 2026 age = true ∧ onset 2025 age = false) ↔ 26 ≤ age ∧ age < 46 := by
  simp [onset]; omega

def disability (ca : Bool) (x : ABLE) := charge ca x.annual x.qualifiedDisabilityExpenses

def able : Article "US:529A" := ⟨direct admissible (disability false)⟩
def stateAble : Article "CA:17140.4" := ⟨direct admissible (disability true)⟩

end TaxLaw.Savings

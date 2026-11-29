import TaxLaw.PensionToRetireeBenefits
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Award)

def IndirectAward (x : Award) :=
  x.securities1042OrSubstitutes ∧ x.sold.stamp ≤ x.allocated.stamp ∧
    (2500 < x.maximumClassOwnershipBP ∨
      (x.allocated.stamp ≤ (ISO.afterMonths x.sold 120).stamp ∨
       ∃ d ∈ x.finalDebtAllocation, x.allocated.stamp ≤ d.stamp) ∧
      (x.electingSeller ∨ x.related267 ∧ (¬x.descendant ∨ 500<x.descendantAllocationBP)))

theorem test_until_last_debt_allocation (x : Award) :
    EmployeePlan.violation x ↔ IndirectAward x := by
  cases z:x.finalDebtAllocation <;>
    simp [IndirectAward,EmployeePlan.violation,EmployeePlan.restrictedUntil,z] <;> grind

/-- §664(g)(5) has no ten-year cutoff and no lineal-descendant safe harbor.
    Use exact ownership basis points after §318, including the controlled
    group and both testing periods. A 1042 award in this calculation is
    an actual allocation, not a mere accrual with no allocation. -/
inductive AllocationToWorker where
  | sold (x : Award)
  | bequest (valid664g related267 family2032 : Bool) (maximumOwnershipBP allocation : Nat)
  deriving Repr, ToJson, FromJson

def forbiddenAllocation : AllocationToWorker → Bool
  | .sold x => EmployeePlan.violation x
  | .bequest holds related family bp _ => holds && (related || family || bp>500)

def accountValue : AllocationToWorker → Nat
  | .sold x => x.benefitValue
  | .bequest _ _ _ _ n => n

def allocationCosts (x : AllocationToWorker) : Bool × Nat × Nat :=
  if forbiddenAllocation x then (true,accountValue x,50*accountValue x)
  else (false,0,0)

def DisallowedOwnership : AllocationToWorker → Prop
  | .sold x => IndirectAward x
  | .bequest holds related family bp _ => holds ∧ (related ∨ family ∨ bp>500)

theorem prohibited_and_deemed (x : AllocationToWorker) (v : Bool × Nat × Nat) :
    some (allocationCosts x)=some v ↔
      (v.1 ↔ DisallowedOwnership x) ∧
      (v.1 → v.2.1=accountValue x) ∧ (¬v.1 → v.2.1=0) ∧ v.2.2=50*v.2.1 := by
  have bad : forbiddenAllocation x ↔ DisallowedOwnership x := by
    cases x <;> simp [forbiddenAllocation,DisallowedOwnership,test_until_last_debt_allocation,or_assoc]
  obtain ⟨b,n,t⟩ := v
  cases z:forbiddenAllocation x <;> simp [allocationCosts,z,←bad] <;> grind

structure DepartingWorker where
  participantElectedWithAllConsents : Bool
  disabilityDeathOrNormalRetirement : Bool
  hiredBackBeforeRequired : Bool
  yearOfSeparation : Nat
  account : Nat
  unpaidLoanShares : Nat
  differentInstallmentsElected : Bool
  deriving Repr, ToJson, FromJson

def workerPayout (q : DepartingWorker) : Option (Option Nat × Option Nat) :=
  if q.account < q.unpaidLoanShares then none
  else some (EmployeePlan.commenceBy q.participantElectedWithAllConsents q.disabilityDeathOrNormalRetirement
               q.hiredBackBeforeRequired q.yearOfSeparation,
             if q.differentInstallmentsElected then none else
               some (EmployeePlan.paymentYears (q.account-q.unpaidLoanShares)))

def PayoutDates (q : DepartingWorker) (v : Option Nat × Option Nat) :=
  q.unpaidLoanShares ≤ q.account ∧
  (v.1=none ↔ ¬q.participantElectedWithAllConsents ∨
               (q.hiredBackBeforeRequired ∧ ¬q.disabilityDeathOrNormalRetirement)) ∧
  (∀ d ∈ v.1,d=q.yearOfSeparation+(if q.disabilityDeathOrNormalRetirement then 1 else 6)) ∧
  (v.2=none ↔ q.differentInstallmentsElected) ∧
  (∀ y ∈ v.2, 5 ≤ y ∧ y ≤ 10 ∧
        (y<10 → q.account ≤ q.unpaidLoanShares+1415000+(y-5)*280000) ∧
        (y>5 → q.account > q.unpaidLoanShares+1415000+(y-6)*280000))

theorem calendar_installments (q : DepartingWorker) (v : Option Nat × Option Nat) :
    workerPayout q=some v ↔ PayoutDates q v := by
  have amt (y : Nat) :
    y=EmployeePlan.paymentYears (q.account-q.unpaidLoanShares) ↔
        5 ≤ y ∧ y ≤ 10 ∧ (y<10 → q.account ≤ q.unpaidLoanShares+1415000+(y-5)*280000) ∧
        (y>5 → q.account > q.unpaidLoanShares+1415000+(y-6)*280000) := by
    simp [EmployeePlan.paymentYears,Retirement.centsUp];omega
  obtain ⟨d,y⟩ := v
  cases d <;> cases y <;>
    simp [workerPayout,EmployeePlan.commenceBy,PayoutDates,←amt] <;> grind
end TaxLaw.RetirementLaw

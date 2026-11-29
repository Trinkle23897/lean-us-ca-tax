import TaxLaw.AffiliatesAndRetirement
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (ForeignAccount)

/-- Evidence under §404A(g)(2). Regulation-specific items,
    timeliness, US cumulative cost, and the foreign tax amounts
    have to be established outside this computation. -/
inductive Evidence404A where
  | foreignAuthority | separatelyIdentifiableForeignReturn | prescribedEquivalent | none
  deriving Repr, ToJson, FromJson, DecidableEq

structure QualifiedOverseas where
  account : ForeignAccount
  writtenPlanDeferringEmployeeCompensation : Bool
  deductibleWithoutTimingProvision : Bool
  restrictedServicesRemovedExcept404a5 : Bool
  furnishedOnTime : Evidence404A
  foreignCurrentDeduction : Nat
  applyForeignCorporateEarningsCap : Bool
  deriving Repr, ToJson, FromJson

def substantiated (q : QualifiedOverseas) :=
  q.writtenPlanDeferringEmployeeCompensation && EmployeePlan.eligibleForeignPlan q.account &&
    q.deductibleWithoutTimingProvision && q.restrictedServicesRemovedExcept404a5 &&
    q.furnishedOnTime != .none &&
    q.foreignCurrentDeduction ≤ q.account.foreignCumulative &&
    q.account.deductedPrior ≤ min q.account.usCumulative q.account.foreignCumulative

def overseasDeduction (q : QualifiedOverseas) : Option (Nat × Nat) :=
  if substantiated q then
    let n := EmployeePlan.cumulative q.account
    some (n, if q.applyForeignCorporateEarningsCap then min n q.foreignCurrentDeduction else n)
  else none

def QualifiesForeign (q : QualifiedOverseas) :=
  let x := q.account
  q.writtenPlanDeferringEmployeeCompensation ∧ x.exclusive ∧ x.elected ∧
  x.servicesNRAExempt ≤ x.totalThisYear ∧ x.totalThisYear > 0 ∧
  90*x.totalThisYear ≤ 100*x.servicesNRAExempt ∧ q.deductibleWithoutTimingProvision ∧
  q.restrictedServicesRemovedExcept404a5 ∧ q.foreignCurrentDeduction ≤ x.foreignCumulative ∧
  q.furnishedOnTime ∈ [Evidence404A.foreignAuthority,.separatelyIdentifiableForeignReturn,.prescribedEquivalent]

theorem reconcile_cumulative_amounts (q : QualifiedOverseas) (v : Nat × Nat) :
    overseasDeduction q = some v ↔ QualifiesForeign q ∧
      v.1 + q.account.deductedPrior = min q.account.usCumulative q.account.foreignCumulative ∧
      v.2 = if q.applyForeignCorporateEarningsCap then min v.1 q.foreignCurrentDeduction else v.1 := by
  have ok : substantiated q ↔ QualifiesForeign q ∧
      q.account.deductedPrior ≤ min q.account.usCumulative q.account.foreignCumulative := by
    cases h:q.furnishedOnTime <;>
      simp [substantiated,QualifiesForeign,EmployeePlan.eligibleForeignPlan,h] <;> grind
  cases v
  simp [overseasDeduction,EmployeePlan.cumulative,ok];grind

def eligibleForeignService (q : Bool × Bool × Bool) :=
  EmployeePlan.eligibleService q.1 q.2.1 q.2.2

theorem exception_404a5 (q : Bool × Bool × Bool) (v : Bool) :
    some (eligibleForeignService q) = some v ↔ (v = false ↔ (q.1 ∨ q.2.1) ∧ ¬q.2.2) := by
  cases v <;> simp [eligibleForeignService,EmployeePlan.eligibleService] <;> grind

def rateInRange (countryMean candidate : Nat) :=
  5*candidate ≥ 4*countryMean && 5*candidate ≤ 6*countryMean

/-- Nonnegative long-term corporate-bond 15-year average for
    the specified country and selected interest rates in common
    units. A continuing permissible rate takes precedence. -/
def reserveRate (q : Nat × Option Nat × Nat) : Option Nat :=
  let mean := q.1
  match q.2.1 with
  | some n => if rateInRange mean n then some n
              else if rateInRange mean q.2.2 then some q.2.2 else none
  | none => if rateInRange mean q.2.2 then some q.2.2 else none

theorem keep_until_outside (q : Nat × Option Nat × Nat) (n : Nat) :
    reserveRate q = some n ↔
    80*q.1 ≤ 100*n ∧ 100*n ≤ 120*q.1 ∧
     (q.2.1 = some n ∨ (n=q.2.2 ∧ ∀ x, q.2.1=some x → 100*x < 80*q.1 ∨ 120*q.1 < 100*x)) := by
  cases e:q.2.1 <;> simp [reserveRate,rateInRange,e] <;> grind

def earnedAbroad : QualifiedOverseas :=
  ⟨⟨true,true,12500,11250,78000,81500,64000⟩,true,true,true,.foreignAuthority,10000,true⟩
end TaxLaw.RetirementLaw

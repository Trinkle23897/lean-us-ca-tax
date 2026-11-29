import TaxLaw.BenefitNotice

namespace TaxLaw.EmployeePlan
open SourceReading Lean

-- §4980E(d)(2),(4), §4980G(d). Fixed full-year category. Partial
-- service amounts are compared at corresponding annual rates.
structure Participant where
  familyPlan : Bool
  usualHours : Nat
  highlyPaid : Bool
  monthsEligible : Nat
  annualDeductible : Nat
  contribution : Nat
  deriving Repr, ToJson, FromJson
def category (p : Participant) := (p.familyPlan,decide (p.usualHours < 30))
def denom (relative : Bool) (p : Participant) :=
  p.monthsEligible*(if relative then p.annualDeductible else 1)
def pairwise (hsa relative : Bool) (a b : Participant) :=
  let one := a.contribution * denom relative b
  let two := b.contribution * denom relative a
  if !hsa || a.highlyPaid == b.highlyPaid then one == two
  else if a.highlyPaid then decide (one ≤ two) else decide (one ≥ two)
def comparableGroup (hsa : Bool) (people : List Participant) :=
  -- Use the same method for *every pair* within this group.
  [true,false].any (fun relative => people.all (fun a => people.all (pairwise hsa relative a)))

structure EmployerAccount where
  hsaNotArcher : Bool
  comparableEmployees : List Participant
  aggregateContributions : Nat
  grantedWaiverCents : Nat
  fixedSelfOrFamilyUniformCalendarGroupConfirmedOutsideCafeteria : Bool
  deriving Repr, ToJson, FromJson
def comparable (e : EmployerAccount) :=
  [true,false].all (fun family => [true,false].all fun part =>
    comparableGroup e.hsaNotArcher (e.comparableEmployees.filter fun p => category p == (family,part)))
def noncomparableCents (e : EmployerAccount) := if comparable e then 0 else 35*e.aggregateContributions
def archer : Article "US:4980E" := ⟨direct (fun e => !e.hsaNotArcher) noncomparableCents⟩
def hsa : Article "US:4980G" := ⟨direct (fun e => e.hsaNotArcher) noncomparableCents⟩

theorem larger_ordinary_permitted (a b : Participant) (h : a.highlyPaid) (k : !b.highlyPaid)
    (s : a.contribution*b.monthsEligible < b.contribution*a.monthsEligible) :
    pairwise true false a b ∧ pairwise false false a b = false := by
  simp_all [pairwise,denom]; omega

structure AccountsTax where
  rulesMet : Bool
  grossCents : Nat
  afterActualWaiverCents : Nat
  deriving Repr, ToJson, DecidableEq
def compare (q : EmployerAccount) : Except String AccountsTax := do
  if !q.fixedSelfOrFamilyUniformCalendarGroupConfirmedOutsideCafeteria ||
   (q.comparableEmployees.map Participant.contribution).sum > q.aggregateContributions ||
   !q.comparableEmployees.all (fun x => x.monthsEligible > 0 && x.monthsEligible ≤ 12 && x.annualDeductible > 0) ||
   q.grantedWaiverCents > noncomparableCents q then
    throw "Establish covered §414 group, eligible classes, HDHP thresholds, uniform contributions over each coverage period, no special HSA family tiers or arrangements and actual waiver."
  return ⟨comparable q,noncomparableCents q,noncomparableCents q-q.grantedWaiverCents⟩
def accountsCompare (saving : Bool) (hours : Nat) : EmployerAccount :=
  ⟨saving,[⟨false,40,true,12,3000,1000⟩,⟨false,hours,false,12,3000,1200⟩],2200,0,true⟩
end TaxLaw.EmployeePlan

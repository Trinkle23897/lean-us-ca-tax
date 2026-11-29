import TaxLaw.ServiceStock

namespace TaxLaw.Remuneration
open SourceReading Lean

/-- Pub. 15-B (2025) Table 2-2, cents per $1,000 per month,
    age at end of the employee's taxable year. -/
def rate (age : Nat) : Nat :=
  if age < 25 then 5 else if age < 30 then 6 else if age < 35 then 8 else
  if age < 40 then 9 else if age < 45 then 10 else if age < 50 then 15 else
  if age < 55 then 23 else if age < 60 then 43 else if age < 65 then 66 else
  if age < 70 then 127 else 206

structure Participation where
  /-- After permitted omissions under §79(d)(3)(B). -/
  employees : Nat
  participants : Nat
  nonKey : Nat
  approvalOr125 : Bool
  uniformBenefits : Bool
  churchExempt : Bool
  deriving ToJson, FromJson, Repr

def nondiscriminatory (p : Participation) :=
  p.churchExempt || (p.uniformBenefits && (p.approvalOr125 ||
    100*p.participants ≥ 70*p.employees || 100*p.nonKey ≥ 85*p.participants))

structure Life where
  plan : Participation
  keyEmployee416 : Bool
  age : Nat
  /-- Combined, level employer coverage after eliminating §79(b)(2) portions. -/
  coverage : Nat
  fullMonths : Nat
  terminatedAndDisabled : Bool
  under72m3 : Bool
  paidFrom420e4 : Bool
  actualCostCents : Nat
  afterTaxEmployeeCents : Nat
  deriving Repr, ToJson, FromJson

def inScope (x : Life) : Bool :=
  !x.terminatedAndDisabled && (!x.under72m3 || x.paidFrom420e4)
def favored (x : Life) := x.keyEmployee416 && !nondiscriminatory x.plan
def costTenths (x : Life) (special : Bool) :=
  let outside := x.coverage - (if special then 0 else 50000)
  let tabular := ((outside+50)/100) * rate x.age * x.fullMonths
  let amount := if special then max tabular (10*x.actualCostCents) else tabular
  amount - 10*x.afterTaxEmployeeCents

def insurance (x : Life) :=
  if inScope x then costTenths x (favored x) else 0

def groupLife : Article "US:79" :=
  ⟨checked inScope favored (fun x => costTenths x false)
    (fun x => costTenths x true) insurance
    (by intro x ok; simp only [insurance,ok,↓reduceIte]; cases favored x <;> rfl)⟩

theorem small_policy (x : Life) (ordinary : favored x = false) (low : x.coverage ≤ 50000) :
    insurance x = 0 := by
  simp [insurance,ordinary,costTenths,Nat.sub_eq_zero_of_le low]

theorem proportions :
    let p := Participation.mk 200 100 85 false true false
    nondiscriminatory p ∧ !nondiscriminatory {p with nonKey := 84} ∧
    nondiscriminatory {p with participants := 140, nonKey := 20} ∧
    !nondiscriminatory {p with uniformBenefits := false} := by decide +kernel

/-- Interest at the underpayment rate plus one percentage point on
    the reconstructed deficiencies must be established separately. -/
structure Deferred where
  year : Nat
  participantAffected : Bool
  planOrOperationFails : Bool
  vestedDeferralsAllYears : Nat
  includedBefore : Nat
  newOffshoreOrRestrictedAssetsUnderB : Nat
  usPremiumInterest : Nat
  caPremiumInterest : Nat
  deriving Repr, ToJson, FromJson

def accelerated (x : Deferred) :=
  (if x.planOrOperationFails && x.participantAffected then
    x.vestedDeferralsAllYears-x.includedBefore else 0) + x.newOffshoreOrRestrictedAssetsUnderB

def increase (state : Bool) (x : Deferred) : Nat :=
  let n := accelerated x
  if n == 0 then 0
  else if state then (n*5+50)/100+x.caPremiumInterest else (n*20+50)/100+x.usPremiumInterest

def failureToDefer : Article "US:409A" :=
  ⟨direct (fun x => accelerated x > 0) (fun x => (accelerated x,increase false x))⟩
def lowerRate : Article "CA:17508.2" :=
  ⟨direct (fun x => x.year ≥ 2013 && accelerated x > 0) (increase true)⟩

theorem unrelated_participant (x : Deferred) (ok : x.participantAffected = false)
    (b : x.newOffshoreOrRestrictedAssetsUnderB = 0) :
    accelerated x = 0 ∧ increase false x = 0 ∧ increase true x = 0 := by
  simp [accelerated,increase,ok,b]

theorem both_rates (x : Deferred) (n : Nat) (h : accelerated x = 100*n) (positive : 0 < n) :
    increase false x = 20*n+x.usPremiumInterest ∧ increase true x = 5*n+x.caPremiumInterest := by
  simp only [increase,h,Bool.false_eq_true,↓reduceIte,beq_iff_eq]
  split <;> omega

end TaxLaw.Remuneration

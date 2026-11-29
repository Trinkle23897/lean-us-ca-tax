import TaxLaw.RothDraw

namespace TaxLaw.EmployeePlan
open Lean SourceReading
open California (Date)

structure Coverage where
  highCompensated : Nat
  highBenefiting : Nat
  otherEmployees : Nat
  othersBenefiting : Nat
  nondiscriminatoryClass : Bool
  averageBenefitHighBP : Nat
  averageBenefitOthersBP : Nat
  deriving Repr, ToJson, FromJson

-- §410(b). Counts and averages after required exclusions and aggregation.
def broadCoverage (c : Coverage) :=
  10*c.othersBenefiting ≥ 7*c.otherEmployees ||
   (c.highCompensated > 0 &&
    10*c.othersBenefiting*c.highCompensated ≥ 7*c.highBenefiting*c.otherEmployees) ||
   (c.nondiscriminatoryClass && 10*c.averageBenefitOthersBP ≥ 7*c.averageBenefitHighBP)
def coverage : Article "US:410" :=
  ⟨direct (fun c => c.othersBenefiting ≤ c.otherEmployees && c.highBenefiting ≤ c.highCompensated)
     broadCoverage⟩
def highPay (ownershipThisOrLastBP previous2024 : Nat) (electTopFifth inTopFifth : Bool) :=
  ownershipThisOrLastBP > 500 || (previous2024 > 155000 && (!electTopFifth || inTopFifth))
def pastPay : Article "US:414" :=
  ⟨direct (fun _ => true)
    (fun t : Nat × Nat × Bool × Bool => highPay t.1 t.2.1 t.2.2.1 t.2.2.2)⟩

-- Maximum ordinary wait, separately from the §401(k) override.
def ordinaryWait (age serviceYears : Nat) (twoYearImmediate exemptSchoolImmediate : Bool) :=
  (age ≥ (if !twoYearImmediate && exemptSchoolImmediate then 26 else 21)) &&
    serviceYears ≥ (if twoYearImmediate then 2 else 1)
def employeeEligible (turned21ByEnd : Bool) (years penultimateHours lastHours : Nat) :=
  turned21ByEnd && (years > 0 || (penultimateHours ≥ 500 && lastHours ≥ 500))
def entryBy (d nextYear : Date) :=
  let m := ISO.afterMonths d 6
  if nextYear.stamp < m.stamp then nextYear else m

theorem two_part_time_years (n : Nat) (h : n ≥ 500) :
    employeeEligible true 0 500 n = true ∧ employeeEligible true 0 499 n = false :=
  by simp [employeeEligible,h]

-- §411(a)(2), §416(b) ordinary nonforfeitable percentage floors.
def vested (benefit topHeavy cliff employeeOwn normalRetirement : Bool) (years : Nat) :=
  let longer := benefit && !topHeavy
  if employeeOwn || normalRetirement then 100
  else if cliff then (if years ≥ (if longer then 5 else 3) then 100 else 0)
  else min 100 (20*(years-(if longer then 2 else 1)))
def protection : Article "US:411" :=
  ⟨direct (fun _ => true)
    (fun t : Bool × Bool × Bool × Bool × Bool × Nat =>
      vested t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)⟩
def topHeavy (key allAccounts : Nat) (statutoryExclusion : Bool) :=
  !statutoryExclusion && key*5 > 3*allAccounts
def minimumTop (heavy nonKey enablesDB : Bool) (highKeyBP compensation : Nat) :=
  if heavy && nonKey then
    Retirement.centsUp (min 350000 compensation * (if enablesDB then 300 else min 300 highKeyBP)) 10000
  else 0
def keyAssets : Article "US:416" :=
  ⟨direct (fun p : Nat × Nat × Bool => decide (p.1 ≤ p.2.1))
    (fun p => topHeavy p.1 p.2.1 p.2.2)⟩

theorem top_boundary (n : Nat) :
    topHeavy (3*n) (5*n) false = false ∧ topHeavy (3*n+1) (5*n) false = true := by
  unfold topHeavy; simp; omega

theorem vested_floor (db heavy cliff retire : Bool) (years : Nat) :
    vested db heavy cliff true retire years = 100 ∧
    vested db heavy cliff false retire years ≤ 100 ∧
    vested db heavy cliff false retire years ≤ vested db heavy cliff false retire (years+1) := by
  simp only [vested,Bool.true_or,Bool.false_or,↓reduceIte]; grind
end TaxLaw.EmployeePlan

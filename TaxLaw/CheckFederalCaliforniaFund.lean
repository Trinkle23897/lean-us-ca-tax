import TaxLaw.CheckAlternatives


namespace TaxLaw.CheckFederalCaliforniaFund
open Lean StatutoryCheck

/-- Assess a single tranche after funding or reserving the higher
    priorities. The amount appropriated and CPI index come from the
    relevant fiscal year's budget records. Amounts are cents. -/
inductive Purpose where
  | calVIP | school | courts | victims | publicInformation | counseling | research | residual
  deriving Repr, DecidableEq, ToJson, FromJson

def baseDollars : Purpose → Nat
  | .calVIP => 75000000
  | .school => 50000000
  | .courts | .victims => 15000000
  | .publicInformation | .counseling => 2500000
  | .research => 1000000
  | .residual => 0

structure Budget where
  purpose : Purpose
  availableAfterPrioritiesCents : Nat
  approvedCumulativeCpiPer10000 : Nat
  legislativeAppropriationCents : Nat
  regentsAccepted : Bool
  researchPriorYearsCents : Nat
  deriving Repr, ToJson, FromJson

def annual (q : Budget) :=
  if q.purpose == .residual then q.availableAfterPrioritiesCents
  else baseDollars q.purpose * q.approvedCumulativeCpiPer10000 / 100

def appropriation (q : Budget) :=
  if q.purpose == .calVIP then q.availableAfterPrioritiesCents
  else if q.purpose == .research && !q.regentsAccepted then 0
  else q.legislativeAppropriationCents

/-- For (c)(7), show both readings if indexing the all-years limit
    as well as the annual amount would change the result. -/
def ceiling (q : Budget) (indexedLifetime : Bool) :=
  if q.purpose == .research then
    let lifetime := if indexedLifetime then annual q else 100000000
    min (annual q) (lifetime - q.researchPriorYearsCents)
  else annual q

def amount (q : Budget) (indexedLifetime : Bool) :=
  min (min (appropriation q) q.availableAfterPrioritiesCents) (ceiling q indexedLifetime)

def Maximum (q : Budget) (indexedLifetime : Bool) (m : Nat) : Prop :=
  m ≤ appropriation q ∧ m ≤ q.availableAfterPrioritiesCents ∧ m ≤ ceiling q indexedLifetime ∧
    (m = appropriation q ∨ m = q.availableAfterPrioritiesCents ∨ m = ceiling q indexedLifetime)

theorem priority_limit (q : Budget) (b : Bool) (n : Nat) :
    amount q b = n ↔ Maximum q b n := by
  unfold amount Maximum
  omega

inductive Funding where
  | available (maximumCents : Nat) (subdivisionEAdministrationCents : Option Nat)
  | checkLifetimeLimit (baseCents indexedCents : Nat)
  deriving Repr, ToJson, DecidableEq

def review : Outcome Funding := .needs "Verify the annual cumulative California CPI adjustment."
def award (q : Budget) :=
  if q.approvedCumulativeCpiPer10000 = 0 && q.purpose != .residual then review
  else
    let n := amount q false
    let adjusted := amount q true
    if n != adjusted then .special (.checkLifetimeLimit n adjusted)
    else .ordinary (.available n (if q.purpose == .residual then none else some (n / 20)))

def Caps (q : Budget) (y : Outcome Funding) : Prop :=
  (q.approvedCumulativeCpiPer10000 = 0 ∧ q.purpose ≠ .residual ∧ y = review) ∨
  ((q.approvedCumulativeCpiPer10000 > 0 ∨ q.purpose = .residual) ∧
    ∃ n m, Maximum q false n ∧ Maximum q true m ∧
      ((n ≠ m ∧ y = .special (.checkLifetimeLimit n m)) ∨
       (n = m ∧ ((q.purpose = .residual ∧ y = .ordinary (.available n none)) ∨
        (q.purpose ≠ .residual ∧ y = .ordinary (.available n (some (5*n/100))))))))

theorem funds_agree (q : Budget) (y : Outcome Funding) : award q = y ↔ Caps q y := by
  have fifth : 5 * amount q false / 100 = amount q false / 20 := by omega
  simp [award, Caps, ← priority_limit, fifth]
  grind

def school : Budget := ⟨.school,700000000,10100,550000000,false,0⟩
def tranche := rule Caps award funds_agree school

theorem first_tranche_is_continuous :
    award {school with legislativeAppropriationCents := 0} = .ordinary (.available 0 (some 0)) ∧
    award {school with purpose := .calVIP, legislativeAppropriationCents := 0} =
      .ordinary (.available 700000000 (some 35000000)) ∧
    award {school with purpose := .research} = .ordinary (.available 0 (some 0)) ∧
    award {school with purpose := .research, regentsAccepted := true, researchPriorYearsCents := 99000000} =
      .special (.checkLifetimeLimit 1000000 2000000) :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaFund

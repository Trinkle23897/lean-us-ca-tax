import TaxLaw.SourceAmounts
namespace TaxLaw.MoveLoss
open Lean
open California (Date)

-- First day in the new status. Status is determined externally
-- under §17014, not from the count of days alone.
inductive Change where
  | allResident
  | noResidence
  | arrive (firstResident : Date)
  | leave (firstNonresident : Date)
  deriving Repr, ToJson, FromJson, DecidableEq

def residenceDays : Change → Option Nat
  | .allResident => some 365
  | .noResidence => some 0
  | .leave d => if d.valid2025 then some (civilDay d - civilDay ⟨2025,1,1⟩) else none
  | .arrive d => if d.valid2025 then some (civilDay ⟨2026,1,1⟩ - civilDay d) else none

structure Prorated where
  residentDays : Nat
  residentPer10000 : Nat
  residentLoss : Nat
  sourceOnlyLoss : Nat
  deriving Repr, ToJson, DecidableEq

def Prorated.total (x : Prorated) := x.residentLoss+x.sourceOnlyLoss

-- Pub. 1100 §J convention. Use the actual length of 2025, rates
-- to 4 decimal places and a distinct rounded amount for each period.
def prorate (n world source : Nat) : Prorated :=
  let part := (10000*n+182)/365
  ⟨n,part,(part*world+5000)/10000, ((10000-part)*source+5000)/10000⟩

theorem endpoints (w s : Nat) :
    (prorate 365 w s).total = w ∧ (prorate 0 w s).total = s := by
  simp [Prorated.total,prorate]; omega

theorem may_first :
    residenceDays (.arrive ⟨2025,5,1⟩) = some 245 ∧
    residenceDays (.leave ⟨2025,5,1⟩) = some 120 ∧
    prorate 245 6000 3000 = ⟨245,6712,4027,986⟩ := by decide +kernel

-- General, post-2018, unexpired NOL. The amounts supplied for the
-- loss year are after the modifications for nonbusiness items, basis,
-- passive, at-risk and excess-loss provisions. No double accrual.
def carry (adjustedSource adjustedElsewhere : Int) : Nat × Nat :=
  ((-(adjustedSource+adjustedElsewhere)).toNat,(-adjustedSource).toNat)

theorem no_world_cap (here abroad : Int) (hereLoss : here < 0) (worldPositive : 0 ≤ here+abroad) :
    (carry here abroad).1 = 0 ∧ (carry here abroad).2 = (-here).toNat ∧
      0 < (carry here abroad).2 := by simp [carry]; omega

-- The year is before 2025. Supplies the adjusted net operating loss
-- if negative or the pre-NOL modified taxable income if nonnegative.
-- The legal suspension facts for the year are determined separately.
def roll (balance : Nat) (income : Int) (suspended : Bool) :=
  if income < 0 then balance + (-income).toNat else
    if suspended then balance else balance - income.toNat

theorem suspension (b : Nat) (x : Int) (s : Bool) :
    Rules.Clauses (0 ≤ x) s (b+(-x).toNat) (b-x.toNat) b (roll b x s) := by
  simp only [Rules.Clauses,roll]; grind

def restatement (opening : Nat × Nat) (here other : Int) (suspended : Bool) :=
  (roll opening.1 (here+other) suspended, roll opening.2 here suspended)

theorem published_balances :
    let y2016 := restatement (0,0) 0 (-125000) false
    let y2021 := restatement y2016 250000 1000000 true
    let y2022 := restatement y2021 (-25000) 50000 false
    let y2023 := restatement y2022 15000 5000 false
    y2022 = (100000,25000) ∧ y2023 = (80000,10000) := by decide +kernel
end TaxLaw.MoveLoss

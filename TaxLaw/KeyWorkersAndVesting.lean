import TaxLaw.ParticipationAndCoverage
namespace TaxLaw.RetirementLaw
open Lean
/-- Ownership already adjusted under §416(i) and expressed here
    in basis points. The officer flag incorporates the head-count
    cap, ranking, and excluded employees. Use the plan year,
    which can precede the year for which top heaviness is tested. -/
structure KeyWorker where
  year : Nat
  highestOwnershipBP : Nat
  compensation : Nat
  includedOfficerWithinLimit : Bool
  deriving Repr, ToJson, FromJson

def keyWorker (p : KeyWorker) : Option Bool :=
  if (p.year != 2024 && p.year != 2025) || p.highestOwnershipBP > 10000 then none
  else some (p.highestOwnershipBP > 500 ||
    (p.highestOwnershipBP > 100 && p.compensation > 150000) ||
    (p.includedOfficerWithinLimit && p.compensation > if p.year = 2025 then 230000 else 220000))

theorem officer_or_owner (p : KeyWorker) (v : Bool) :
    keyWorker p = some v ↔ p.year ∈ [2024,2025] ∧ p.highestOwnershipBP ≤ 10000 ∧
     (v ↔ (500 < p.highestOwnershipBP) ∨ (100 < p.highestOwnershipBP ∧ 150000 < p.compensation) ∨
        (p.includedOfficerWithinLimit ∧
          ((p.year = 2024 ∧ 220000 < p.compensation) ∨ (p.year = 2025 ∧ 230000 < p.compensation)))) := by
  cases v <;> simp [keyWorker] <;> grind

structure AssetValues where
  key : Nat
  all : Nat
  deriving Repr, ToJson, FromJson

/-- Eligible DB present values and DC balances, including
    §416(g)(3) adjustments, aggregated at the determination date. -/
structure GroupAssets where
  individuallyOrEntireGroup : List AssetValues
  simpleAccount : Bool
  qualifyingSafeHarborOnly : Bool
  qualifyingStarterOrDeferralOnly : Bool
  otherSpecialExclusion : Bool
  deriving Repr, ToJson, FromJson

def omitted416 (x : GroupAssets) :=
  x.simpleAccount || x.qualifyingSafeHarborOnly || x.qualifyingStarterOrDeferralOnly || x.otherSpecialExclusion
def totalAssets (x : GroupAssets) (value : AssetValues → Nat) := (x.individuallyOrEntireGroup.map value).sum

def groupHeavy (x : GroupAssets) : Option Bool :=
  if x.individuallyOrEntireGroup.isEmpty || x.individuallyOrEntireGroup.any (fun a => a.key > a.all) then none
  else some (EmployeePlan.topHeavy (totalAssets x AssetValues.key) (totalAssets x AssetValues.all) (omitted416 x))

theorem group_over_sixty (x : GroupAssets) (v : Bool) :
    groupHeavy x = some v ↔ x.individuallyOrEntireGroup ≠ [] ∧
     (∀ a ∈ x.individuallyOrEntireGroup, a.key ≤ a.all) ∧
     (v ↔ ¬x.simpleAccount ∧ ¬x.qualifyingSafeHarborOnly ∧ ¬x.qualifyingStarterOrDeferralOnly ∧
        ¬x.otherSpecialExclusion ∧ 60*totalAssets x AssetValues.all < 100*totalAssets x AssetValues.key) := by
  cases v <;> simp [groupHeavy,EmployeePlan.topHeavy,omitted416] <;> grind

structure VestedShare where
  definedBenefit : Bool
  applicableDB411a13 : Bool
  topHeavyVestingApplies : Bool
  cliff : Bool
  employeeContribution : Bool
  normalRetirement : Bool
  creditedYears : Nat
  deriving Repr, ToJson, FromJson

def minimumVested (q : VestedShare) :=
  if q.definedBenefit && q.applicableDB411a13 && q.creditedYears ≥ 3 then 100
  else EmployeePlan.vested q.definedBenefit q.topHeavyVestingApplies q.cliff
    q.employeeContribution q.normalRetirement q.creditedYears

def VestingSchedule (q : VestedShare) (v : Nat) :=
  let db := q.definedBenefit ∧ ¬q.topHeavyVestingApplies
  let fullyNow := q.employeeContribution ∨ q.normalRetirement ∨
     (q.definedBenefit ∧ q.applicableDB411a13 ∧ q.creditedYears ≥ 3)
  let waiting := if db then 2 else 1
  if fullyNow then v = 100
  else if q.cliff then
     (v=100 ∧ (if db then 5 else 3) ≤ q.creditedYears) ∨ (v=0 ∧ q.creditedYears < if db then 5 else 3)
  else
     (v=0 ∧ q.creditedYears ≤ waiting) ∨
     (v=100 ∧ waiting+5 ≤ q.creditedYears) ∨
     (waiting < q.creditedYears ∧ q.creditedYears < waiting+5 ∧ v+20*waiting = 20*q.creditedYears)

theorem full_and_graded (q : VestedShare) (v : Nat) :
    some (minimumVested q) = some v ↔ VestingSchedule q v := by
  simp [minimumVested,VestingSchedule,EmployeePlan.vested]
  grind

def pooled (added : Nat) : GroupAssets := ⟨[⟨300000,600000⟩,⟨300000+added,400000⟩],false,false,false,false⟩
end TaxLaw.RetirementLaw

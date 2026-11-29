import TaxLaw.NoPersonalDeduction
import TaxLaw.AssistancePlan
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual
open PersonalCredit (Plan)
deriving instance Repr,ToJson,FromJson for Plan
structure TaxPeriod where
  begins : California.Date
  filing : Filing
  agi : Int
  deriving Repr,ToJson,FromJson

-- P.L. 119-21, §§70405(b) and 70404(b). Local comparisons cover
-- 2025 and 2026 begins only. Apply the update by tax year start,
-- never the date on which the 2025 return was filed or processed.
def inForce (amended : Bool) (d : California.Date) :=
  d.valid && (d.year == 2025 || d.year == 2026) && (amended == decide (d.stamp > 20251231))
def years (amended : Bool) (x : TaxPeriod) := x.begins.valid ∧
      (if amended then x.begins.year = 2026 else x.begins.year = 2025)
theorem first_year (a : Bool) (x : TaxPeriod) : inForce a x.begins ↔ years a x := by
  have bounds : x.begins.valid → x.begins.day ≤ 31 ∧ x.begins.month ≤ 12 := by
    simp [California.Date.valid]
    grind
  cases a <;> simp [inForce,years,California.Date.stamp] <;> grind

def rate (a : Bool) (x : TaxPeriod) :=
  if inForce a x.begins then
    some (if a then D.cdccPercent2026 (x.filing == .mfj) x.agi else D.cdccPercent2025 x.agi)
  else none
def creditRate (a : Bool) (x : TaxPeriod) : Int :=
  let reduction := (max 0 (x.agi-15000)+1999)/2000
  let second := if x.filing = .mfj then (max 0 (x.agi-150000)+3999)/4000
                else (max 0 (x.agi-75000)+1999)/2000
  max 20 (if a then max 35 (50-reduction) - second else 35-reduction)
theorem date_and_rate (a : Bool) (x : TaxPeriod) (v : Int) :
  rate a x = some v ↔ years a x ∧ v = creditRate a x := by
  by_cases f : x.filing = .mfj <;> cases a <;>
    simp [rate,first_year,creditRate,D.cdccPercent2025,D.cdccPercent2026,D.ceilDiv,D.pos,f] <;> omega

def ceiling129 (a : Bool) (x : TaxPeriod) :=
  if inForce a x.begins then some (JointCondition.assistanceCap x.begins.year x.filing) else none
theorem each_period_limit (a : Bool) (x : TaxPeriod) (v : Nat) :
  ceiling129 a x = some v ↔ years a x ∧
     (if x.filing = .mfs then 2*v else v) = (if a then 7500 else 5000) := by
  simp only [ceiling129,first_year,JointCondition.assistanceCap,years]
  cases a <;> grind

def coveredByPlan (p : Plan) : Nat × Nat :=
  (PersonalCredit.excludable p,p.paidByPlan-PersonalCredit.excludable p)
theorem one_exclusion (x : Plan) (r : Nat × Nat) :
  some (coveredByPlan x) = some r ↔
    r.1+r.2 = x.paidByPlan ∧
    r.1 = if !x.qualifiedPlanAndProvider then 0 else
      min (min x.qualifiedCost x.paidByPlan) (min (if x.effectiveFiling = .mfs then 2500 else 5000)
        (if x.effectiveFiling = .mfj ∨ x.effectiveFiling = .mfs then min x.earned x.spouseEarned else x.earned)) := by
  cases r
  simp [coveredByPlan,PersonalCredit.excludable,PersonalCredit.benefitLimit]
  grind
def window (amended : Bool) : TaxPeriod := ⟨if amended then ⟨2026,1,1⟩ else ⟨2025,12,31⟩,.hoh,45001⟩
end TaxLaw.ParentLaw

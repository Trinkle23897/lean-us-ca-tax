import TaxLaw.PriorityWages
namespace TaxLaw.Priority
open Lean
open Quoted

open TaxCode.Individual
-- The activity must already be a qualified §199A(d) trade or
-- business. For the §469(h) test, spouse time is included even on
-- separate returns. Use the activity's signed, allowable share.
def contribution (year : Nat) (w : Passive.Work) (q : Bool) (income : Int) : Int :=
  if q && Passive.participatesIn year w then income else 0

theorem qualified_and_material (year : Nat) (w : Passive.Work) (q : Bool) (x : Int) :
    let result := Passive.participatesIn year w
    interpret activity (some true) (given activityAt .satisfiesCitedDescription result) =
      found (.meetsCitedCriterion result) ∧
    (contribution year w q x ≠ 0 ↔ q ∧ result ∧ x ≠ 0) ∧
    (q → result → contribution year w q x = x) := by
  refine ⟨choose activityAt .meaning false "section 469(h)" _ (by decide),?_⟩
  simp [contribution]; grind

def eligibleFloor (p : Period) (x : Int) := p == .y26 && x ≥ 1000
def activeDeduction (p : Period) (x : Int) (base : Nat) :=
  if eligibleFloor p x then max 400 base else base

theorem floor_effect (p : Period) (x : Int) (raw : Nat) :
    QBI.minimum2026 p.year x.toNat raw = some (activeDeduction p x raw) ∧
    (activeDeduction p x raw > raw ↔ p = .y26 ∧ 1000 ≤ x ∧ raw < 400) ∧
    (activeDeduction p x raw ≠ raw → activeDeduction p x raw = 400) := by
  cases p <;> simp [QBI.minimum2026,Period.year,activeDeduction,eligibleFloor] <;> grind

-- The 2026 exception compares §199A(a) calculated *without* §(i)
-- against $400. It neither substitutes the floor for a larger
-- result nor changes the starting amount. Scope: eligible individual.
theorem priority_of_minimum (x : Int) (raw : Nat) (applicable : 1000 ≤ x) :
    interpret activeFloor (some true)
      (given activeFloorAt .exceptionAltersCurrentRule (decide (raw < 400))) =
      found (if raw < 400 then .useReferencedException else .noDisplacement) ∧
    interpret beforeFloor (some true) (given beforeFloorAt .computationWithinInstruction true) =
      found .omitReferenceForThisComputation ∧
    QBI.minimum2026 2026 x.toNat raw = some (max 400 raw) ∧
    QBI.minimum2026 2025 x.toNat raw = some raw := by
  refine ⟨?_,choose beforeFloorAt .disregarding false "this subsection" true (by decide),?_⟩
  · simpa [activeFloor,Relation.issue,apply] using
      choose activeFloorAt .exceptFor false "subsection (i)" (decide (raw < 400)) (by decide)
  · simp [QBI.minimum2026,show x.toNat ≥ 1000 by omega]

-- Common tests (a)(1),(5),(6) continue to apply to limited partners.
def longHistory : Passive.Work :=
  {Passive.work 0 0 with
    limitedPartnershipOnly := true,
    priorIndependentlyMaterialYears := [2015,2016,2017,2018,2019,2019]}

theorem window_moves :
    Passive.participatesIn 2025 longHistory ∧ ¬Passive.participatesIn 2026 longHistory ∧
    Passive.participatesIn 2026 {longHistory with priorIndependentlyMaterialYears :=
      2025::longHistory.priorIndependentlyMaterialYears} := by decide +kernel
end TaxLaw.Priority

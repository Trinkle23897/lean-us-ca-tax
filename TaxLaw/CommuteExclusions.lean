import TaxLaw.CampusValuation
import TaxLaw.MovingFlow
namespace TaxLaw.ExclusionLaw
open Lean
-- §132(f)(5)(F) in the January 2025 conformity text. One
-- employee, twelve entries, January through December.
structure CycleMonth where
 regularlySubstantialCommutingByBicycle : Bool
 receivedVanTransitOrParkingBenefit : Bool
 deriving Repr,ToJson,FromJson,DecidableEq
def overlaps (x : CycleMonth) := x.receivedVanTransitOrParkingBenefit
def cycleMonth (x : CycleMonth) := x.regularlySubstantialCommutingByBicycle && !overlaps x
theorem earned_months (xs : List CycleMonth) (x : CycleMonth) :
 x ∈ xs.filter cycleMonth ↔ x ∈ xs ∧ x.regularlySubstantialCommutingByBicycle ∧ ¬overlaps x := by
 simp [cycleMonth]
structure BicycleYear where
 months : List CycleMonth
  -- Only eligible reasonable purchase, improvement, repair and
  -- storage for a bicycle used regularly to commute.
 costsIncurred2025 : Nat
 reimbursement : Nat
 reimbursedOn : California.Date
 otherQualifiedAlreadyReimbursed : Nat
 derivesFromSalaryReduction : Bool
 deriving Repr,ToJson,FromJson
def allowance (x : BicycleYear) := 20*(x.months.filter cycleMonth).length
def commute (ca : Bool) (x : BicycleYear) : Option Nat :=
 if !x.reimbursedOn.valid || x.months.length != 12 ||
      x.otherQualifiedAlreadyReimbursed>x.costsIncurred2025 then none
 else if ca && x.reimbursedOn.stamp≥20250101 && x.reimbursedOn.stamp<20260401 &&
    !x.derivesFromSalaryReduction then
   some (min x.reimbursement (min (allowance x) x.costsIncurred2025-x.otherQualifiedAlreadyReimbursed))
 else some 0
theorem annual_commute (ca : Bool) (x : BicycleYear) (v : Nat) :
 commute ca x=some v ↔ x.reimbursedOn.valid ∧ x.months.length=12 ∧
 x.otherQualifiedAlreadyReimbursed≤x.costsIncurred2025 ∧
 (if ca ∧ ¬x.derivesFromSalaryReduction ∧ 20250101≤x.reimbursedOn.stamp ∧ x.reimbursedOn.stamp≤20260331
 then v=min (allowance x-x.otherQualifiedAlreadyReimbursed)
            (min x.reimbursement (x.costsIncurred2025-x.otherQualifiedAlreadyReimbursed))
 else v=0) := by
 have k : x.reimbursedOn.valid → (x.reimbursedOn.stamp<20260401 ↔ x.reimbursedOn.stamp≤20260331) := by
   intro h
   have ht : x.reimbursedOn.day≤31 := by
     simp [California.Date.valid] at h
     grind
   simp [California.Date.valid,California.Date.stamp] at *; omega
 simp [commute]; grind
theorem bicycle_bound (ca : Bool) (x : BicycleYear) (v : Nat) (h : commute ca x=some v) :
 v≤240 := by
 obtain ⟨_,len,_,h'⟩:=(annual_commute _ _ _).mp h
 have k:=List.length_filter_le cycleMonth x.months
 simp only [allowance] at h'
 split at h' <;> omega
def rides (usesPass : Bool) : BicycleYear :=
 ⟨⟨true,usesPass⟩::List.replicate 11 ⟨true,false⟩,350,285,⟨2026,3,31⟩,0,false⟩

-- 2025. Amount tested for §132(g)(1), excluding prior actual
-- deductions, established in eligibleToExcludeIfMoveQualifies.
def relocate2025 (ca : Bool) (x : Relocate.Move) :=
 if Relocate.clean x then some (Relocate.result ca x) else none
def ExpensesMoved (ca : Bool) (x : Relocate.Move) (v : Relocate.Result) : Prop :=
 Relocate.clean x ∧
 (v.allowed=true ↔ Relocate.military x ∨
 (ca ∧ x.event≠.other ∧ (x.beyondUSOrTerritories → x.citizenOrResident) ∧
  50≤x.distanceToNewWork-x.distanceToFormerWork ∧
  (Relocate.timePassed x ∨ x.electWhileStillExpectedAndPossible))) ∧
 v.deducted+v.excluded=(if v.allowed then Relocate.cost x else 0) ∧
 v.excluded+v.wages=x.reimbursement ∧
 v.excluded=min (v.excluded+v.deducted) x.eligibleToExcludeIfMoveQualifies ∧
 (v.revisitTimeTest=true ↔ v.allowed ∧ ¬Relocate.timePassed x)
theorem costs_moved (ca : Bool) (x : Relocate.Move) (v : Relocate.Result) :
 relocate2025 ca x=some v ↔ ExpensesMoved ca x v := by
 have p : Relocate.allowed ca x ↔ Relocate.military x ∨
   (ca ∧ x.event≠.other ∧ (x.beyondUSOrTerritories → x.citizenOrResident) ∧
    50≤x.distanceToNewWork-x.distanceToFormerWork ∧
    (Relocate.timePassed x ∨ x.electWhileStillExpectedAndPossible)) := by simp [Relocate.allowed];grind
 rcases v with ⟨b,d,e,w,k⟩
 simp [relocate2025,ExpensesMoved,← p,Relocate.result,Relocate.clean,sameAnswer b,sameAnswer k]
 grind
def shortCommute (miles : Nat) := (Relocate.relocation miles).move
end TaxLaw.ExclusionLaw

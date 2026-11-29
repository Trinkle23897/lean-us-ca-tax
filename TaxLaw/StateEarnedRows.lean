import TaxLaw.StateCreditAnnual
namespace TaxLaw.FilingCredit
open Lean
-- An independently checkable arithmetic description of all 658
-- FOUR-COLUMN intervals actually PRINTED by FTB. The second-range
-- parameters below are a fit to the posted cells. They are not
-- asserted to be legally unique or to replace §17052(o). In
-- particular 545 here differs from the nominal 543 in tail19.
def fitted : Nat → Int × Int × Int
  | 0 => (5451,545,108)
  | 1 => (11798,633,354)
  | 2 => (17779,420,494)
  | _ => (17987,415,501)

/-- Twice the midpoint of [50i+1,50i+50], evaluated at the annual
    Budget Act factor. Nonzero terminal credits are at least $1. -/
def prediction (row k : Nat) (coefficients : Int × Int × Int) : Int :=
  let mid := (100*row+51 : Nat)
  let primary := (primaryNominal k).1
  let pivot := 2*(peak25 k : Int)
  let (t,a,b) := coefficients
  let value :=
    if (mid:Int) < 2*t then primary * min (mid:Int) (2*pivot-mid)
    else 2*a*t - b*(mid-2*t)
  max 1 ((value * effectiveBp enacted2025 + 100000000) / 200000000)

def modeled (row k : Nat) := prediction row k (fitted k)

abbrev CARow := Int × Int × Int × Int
def four (i : Nat) : CARow := (modeled i 0, modeled i 1, modeled i 2, modeled i 3)
def posted (first : Nat) : List CARow → Bool
  | [] => true
  | r::rs => r == four first && posted (first+1) rs

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000 in
theorem state_cells : posted 0 California.earnedRows.toList = true := by decide +kernel

private theorem byRow (rs : List CARow) (start : Nat) (h : posted start rs)
    (i : Nat) (bound : i < rs.length) : rs[i] = four (start+i) := by
  induction rs generalizing i start with
  | nil => simp at bound
  | cons r rs ih =>
    simp only [posted,Bool.and_eq_true,beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have hi : j < rs.length := by simpa using bound
      simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using ih (start+1) h.2 j hi

def compressed (k : Nat) (x : Int) :=
  if 1 ≤ x ∧ x ≤ 32900 then modeled ((x-1)/50).toNat k else 0

theorem ftb_amounts (k : Nat) (i : Int) : compressed k i = California.earnedTable i k := by
  unfold compressed California.earnedTable
  by_cases interval : 1 ≤ i ∧ i ≤ 32900
  · simp only [ite_eq_left interval,dite_eq_left interval]
    have b : ((i-1)/50).toNat < California.earnedRows.toList.length := by
      simp only [Array.length_toList,California.earnedRows_size]; omega
    have r := byRow _ 0 state_cells _ b
    simp only [Nat.zero_add,Array.getElem_toList] at r
    rw [r]
    match k with
    | 0 | 1 | 2 | _+3 => rfl
  · simp only [ite_eq_right interval,dite_eq_right interval]

theorem federal_state_table (k n : Nat) (joint : Bool) (wages : Int) :
    lookup k joint wages = some (TaxCode.Individual.D.eicTable k joint wages) ∧
      California.earnedTable wages n = compressed n wages :=
  ⟨publication596 k joint wages, (ftb_amounts n wages).symm⟩

-- An isolated one-coefficient diagnostic. It does not adjudicate a
-- legal conflict or establish that the department used this model.
theorem nominal_is_not_a_fit :
    let nominal := (tail19 0).creditBp
    prediction 109 0 (5451,nominal,108) ≠ California.earnedTable 5451 0 := by
  rw [←ftb_amounts]
  decide +kernel
end TaxLaw.FilingCredit

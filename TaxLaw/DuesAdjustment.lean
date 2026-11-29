import TaxLaw.PublisherLiability
namespace TaxLaw.Conditional
open Lean
-- §456(d), Reg. §1.456-7. Per-year slices of dues that would
-- have been included for that year if elected three years earlier.
-- The amount also taxed during those three years can be smaller.
structure Slice where
  yearOriginallyReceived : Nat
  yearIncludedAgain : Nat
  addition : Nat
  taxedDuringLookback : Nat
  deriving Repr, FromJson, ToJson

def during (first : Nat) (s : Slice) :=
  s.yearOriginallyReceived < first && first ≤ s.yearOriginallyReceived+3 &&
    first ≤ s.yearIncludedAgain && s.yearIncludedAgain < first+3

def additional (first year : Nat) (s : Slice) :=
  if during first s && year == s.yearIncludedAgain then s.addition else 0

-- In fifths of a dollar. Net and round all slices once, not each
-- payment. Reg. §1.456-7(b) permits acceleration under cessation
-- WITH inclusion of the entire remaining post-election income.
def deductionFifths (first year : Nat) (ceasedWithEntireIncome : Option Nat) (s : Slice) :=
  let i := s.yearIncludedAgain
  let old := min s.taxedDuringLookback s.addition
  if during first s && i ≤ year && year < i+5 && ceasedWithEntireIncome.all (year ≤ ·)
  then old * (if ceasedWithEntireIncome == some year then i+5-year else 1) else 0

theorem old_receipt (start year : Nat) (r : Slice) (exitYear : Option Nat) :
    (0 < additional start year r →
      r.yearOriginallyReceived < start ∧ start ≤ r.yearOriginallyReceived+3 ∧
      start ≤ year ∧ year < start+3 ∧ year = r.yearIncludedAgain) ∧
    (r.taxedDuringLookback = 0 → deductionFifths start year exitYear r = 0) := by
  simp [additional,during,deductionFifths]; grind

theorem fifths (start : Nat) (r : Slice) (h : during start r) (k : Nat) (p : k < 5) :
    deductionFifths start (r.yearIncludedAgain+k) none r = min r.taxedDuringLookback r.addition ∧
    deductionFifths start (r.yearIncludedAgain+k) (some (r.yearIncludedAgain+k)) r =
      min r.taxedDuringLookback r.addition*(5-k) ∧
    deductionFifths start (r.yearIncludedAgain+5) none r = 0 := by
  simp [deductionFifths,h,show r.yearIncludedAgain+k < r.yearIncludedAgain+5 by omega]
  grind

theorem made_whole (start : Nat) (r : Slice) (h : during start r)
    (alreadyReported : r.taxedDuringLookback = r.addition) (k : Nat) (p : k < 5) :
    k*r.addition + deductionFifths start (r.yearIncludedAgain+k) (some (r.yearIncludedAgain+k)) r =
    5*r.addition := by
  rw [(fifths start r h k p).2.1,alreadyReported,Nat.min_self,Nat.mul_comm r.addition,←Nat.add_mul,
    show k+(5-k)=5 by omega]

structure Transition where
  firstElection : Nat
  slices : List Slice
  includeAllOnCessationThisYear : Bool
  newIncomeThisYear : Nat
  membershipValidCompleteRatableHistoryAndElectionConfirmed : Bool
  deriving Repr, FromJson, ToJson

structure DuesTax where
  yearIncome : Nat
  additionalThisYear : Nat
  deductibleInFifths : Nat
  netInFifths : Int
  netDollars : Int
  deriving Repr, ToJson, DecidableEq

def dues2025 (q : Transition) : Except String DuesTax :=
  let first := q.firstElection
  if !q.membershipValidCompleteRatableHistoryAndElectionConfirmed ||
    first > 2025 || first < 1961 || !q.slices.all (fun s =>
       during first s && s.taxedDuringLookback ≤ s.addition && s.yearIncludedAgain ≤ 2025)
  then .error "Confirm the §456 election, no §381 carryover and all old dues in the three-year transition, by receipt and allocation year."
  else
    let early := if q.includeAllOnCessationThisYear then some 2025 else none
    let second := (q.slices.map (additional first 2025)).sum
    let deduction := (q.slices.map (deductionFifths first 2025 early)).sum
    let total := ((q.newIncomeThisYear + second)*5:Int) - deduction
    .ok ⟨q.newIncomeThisYear,second,deduction,total,(total+2)/5⟩
end TaxLaw.Conditional

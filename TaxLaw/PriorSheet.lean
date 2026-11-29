import TaxLaw.PriorCalc
namespace TaxLaw.Assess
open Lean
open TaxCode.Individual (Filing)
open Printed (Line entry)
-- Normalized half-open ranges. FTB's inclusive upper limit is
-- converted to one greater than the printed dollar amount.
def checks (state : Bool) (r : Line) :=
  priorPlace state r.first == priorPlace state (r.past-1) &&
  table24 state .single r.first == r.single && table24 state .mfj r.first == r.joint &&
  table24 state .mfs r.first == r.separate && table24 state .hoh r.first == r.head
theorem entire_row (s : Bool) (r : Line) (f : Filing) (t : Int) (ok : checks s r)
    (a : r.first ≤ t) (b : t < r.past) : table24 s f t = r.amount f := by
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at ok
  have one := ordered_place s a
  have last := ordered_place s (show t ≤ r.past-1 by omega)
  have eq : priorPlace s t = priorPlace s r.first := by omega
  unfold table24
  rw [eq]
  cases f with
  | single => exact ok.1.1.1.2
  | mfj | qss => exact ok.1.1.2
  | mfs => exact ok.1.2
  | hoh => exact ok.2

def check24 (s : Bool) (lo hi : Int) : List Line → Bool
  | [] => lo == hi
  | r :: rows => lo == r.first && r.first < r.past && checks s r && check24 s r.past hi rows
structure Sheet (s : Bool) (lo hi : Int) where
  lines : List Line
  checked : check24 s lo hi lines = true
def Sheet.append {s : Bool} {a b c : Int} (l : Sheet s a b) (r : Sheet s b c) : Sheet s a c :=
  ⟨l.lines ++ r.lines, by
    obtain ⟨xs,h⟩ := l
    induction xs generalizing a with
    | nil => simp [check24] at h; simpa [h] using r.checked
    | cons x xs ih =>
      simp only [check24, Bool.and_eq_true] at h
      simp only [List.cons_append,check24,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩⟩

theorem all_dollars {s : Bool} {a b : Int} (p : Sheet s a b) (f : Filing) (x : Int)
    (lo : a ≤ x) (hi : x < b) : entry f x p.lines = some (table24 s f x) := by
  obtain ⟨xs,h⟩ := p
  induction xs generalizing a with
  | nil => simp [check24] at h; omega
  | cons r rs ih =>
    simp only [check24,Bool.and_eq_true,beq_iff_eq] at h
    have low : r.first ≤ x := by omega
    by_cases top : x < r.past
    · simp [entry,low,top,entire_row s r f x h.1.2 low top]
    · simpa [entry,top] using ih (a:=r.past) (by omega) h.2
end TaxLaw.Assess

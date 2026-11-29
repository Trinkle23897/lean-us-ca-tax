import TaxLaw.Capital
import California.FTB

namespace TaxLaw.Printed
open TaxCode.Individual TaxCode.Forms.ScheduleD

/-! Form 1040, ordinary line 16. The upper bound in the printed IRS table
    is exclusive. The data are independent of the §1(j) rate schedules. -/
structure Line where
  first : Int
  past : Int
  single : Int
  joint : Int
  separate : Int
  head : Int

def Line.amount (r : Line) : Filing → Int
  | .single => r.single
  | .mfj | .qss => r.joint
  | .mfs => r.separate
  | .hoh => r.head

def fits (r : Line) : Bool := decide (
  C.midpoint2 r.first = C.midpoint2 (r.past - 1) ∧
  C.tableTax .single r.first = r.single ∧ C.tableTax .mfj r.first = r.joint ∧
  C.tableTax .mfs r.first = r.separate ∧ C.tableTax .hoh r.first = r.head)

private theorem monotone (a b : Int) (h : a ≤ b) : C.midpoint2 a ≤ C.midpoint2 b := by
  unfold C.midpoint2
  repeat' split
  all_goals omega

theorem fits_all (r : Line) (ok : fits r = true) (f : Filing) (x : Int)
    (lo : r.first ≤ x) (hi : x < r.past) : C.tableTax f x = r.amount f := by
  simp only [fits, decide_eq_true_eq] at ok
  have l := monotone _ _ lo
  have h := monotone x (r.past - 1) (by omega)
  have m : C.midpoint2 x = C.midpoint2 r.first := by omega
  unfold C.tableTax
  rw [m]
  cases f with
  | single => exact ok.2.1
  | mfj | qss => exact ok.2.2.1
  | mfs => exact ok.2.2.2.1
  | hoh => exact ok.2.2.2.2

def continuous (a b : Int) : List Line → Bool
  | [] => a == b
  | l :: ls => decide (a = l.first ∧ l.first < l.past ∧ fits l = true) && continuous l.past b ls

def entry (f : Filing) (x : Int) : List Line → Option Int
  | [] => none
  | l :: ls => if l.first ≤ x ∧ x < l.past then some (l.amount f) else entry f x ls

theorem lookup_exact (rows : List Line) (a b : Int) (ok : continuous a b rows = true)
    (f : Filing) (x : Int) (lo : a ≤ x) (hi : x < b) :
    entry f x rows = some (C.tableTax f x) := by
  induction rows generalizing a with
  | nil => simp [continuous] at ok; omega
  | cons r rs ih =>
    simp only [continuous, Bool.and_eq_true, decide_eq_true_eq] at ok
    have low : r.first ≤ x := by omega
    by_cases top : x < r.past
    · simp [entry, low, top, fits_all r ok.1.2.2 f x low top]
    · simpa [entry, top] using ih _ ok.2 (by omega)

structure Pages (first past : Int) where
  lines : List Line
  checked : continuous first past lines = true

def Pages.join {a b c : Int} (left : Pages a b) (right : Pages b c) : Pages a c :=
  ⟨left.lines ++ right.lines, by
    obtain ⟨xs,h⟩ := left
    induction xs generalizing a with
    | nil => simp [continuous] at h; simpa [h] using right.checked
    | cons x xs ih =>
      simp only [continuous, Bool.and_eq_true] at h
      simp only [List.cons_append, continuous, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩⟩

end TaxLaw.Printed

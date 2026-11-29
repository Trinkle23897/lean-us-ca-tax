import TaxLaw.ChildCredit
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

/-! Publication 596 has $50 bands [first,past). Its eight footnotes
    split the last partial band of EACH column. The California table
    has closed bands running from 50i+1 through 50i+50. -/
structure Row where
  first : Int
  past : Int
  dollars : List Int

def col (children : Nat) (joint : Bool) : Nat :=
  min children 3 + if joint then 4 else 0

theorem child_columns (k : Nat) (j : Bool) :
    col k j < 8 ∧ D.eicParams (col k j % 4) = D.eicParams k ∧ decide (col k j ≥ 4) = j := by
  cases j <;> match k with
  | 0 | 1 | 2 => simp [col]
  | n+3 =>
    have m : min (n+3) 3 = 3 := by omega
    simp [col,m,D.eicParams]

-- Every integer between the two endpoints has the same IRS
-- printed amount if BOTH endpoints are below the cutoff or
-- BOTH are at/above it, and the row fits within one $50 band.
def cell (r : Row) (c : Nat) : Bool :=
  let k := c % 4
  let joint := decide (c ≥ 4)
  let cutoff := (D.eicParams k).co joint
  decide ((r.past ≤ cutoff ∨ cutoff ≤ r.first) ∧
    r.dollars[c]? = some (D.eicTable k joint r.first))

def checked (r : Row) := decide (0 < r.first ∧ r.first < r.past ∧
    r.first/50 = (r.past-1)/50 ∧ r.dollars.length = 8) && (List.range 8).all (cell r)

theorem entire_interval (r : Row) (k : Nat) (joint : Bool) (x : Int)
    (ok : checked r) (lo : r.first ≤ x) (hi : x < r.past) :
    r.dollars[col k joint]? = some (D.eicTable k joint x) := by
  obtain ⟨bounds,params,filing⟩ := child_columns k joint
  simp only [checked,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have c := ok.2 _ bounds
  simp only [cell,filing,decide_eq_true_eq,D.eicTable,params] at c
  have h : r.first/50 = x/50 := by omega
  unfold D.eicTable
  rw [c.2]
  unfold D.eicTab
  have gate : (r.first ≤ 0 ∨ (D.eicParams k).co joint ≤ r.first) ↔
      (x ≤ 0 ∨ (D.eicParams k).co joint ≤ x) := by omega
  simp only [gate,h]

def fits (first past : Int) : List Row → Bool
  | [] => first == past
  | r::rest => first == r.first && checked r && fits r.past past rest

def read (k : Nat) (j : Bool) (x : Int) : List Row → Option Int
  | [] => none
  | r::rest => if r.first ≤ x ∧ x < r.past then r.dollars[col k j]? else read k j x rest

theorem through_last (xs : List Row) (first past : Int) (ok : fits first past xs)
    (k : Nat) (j : Bool) (x : Int) (a : first ≤ x) (b : x < past) :
    read k j x xs = some (D.eicTable k j x) := by
  induction xs generalizing first with
  | nil => simp [fits] at ok; omega
  | cons r xs ih =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at ok
    have h : r.first ≤ x := by omega
    by_cases upper : x < r.past
    · simpa [read,h,upper] using entire_interval r k j x ok.1.2 h upper
    · simpa [read,h,upper] using ih _ ok.2 (by omega)

structure Page (first past : Int) where
  rows : List Row
  verified : fits first past rows

def join {a b c : Int} (p : Page a b) (q : Page b c) : Page a c :=
  ⟨p.rows++q.rows,by
    obtain ⟨rows,ok⟩ := p
    induction rows generalizing a with
    | nil => simp [fits] at ok; simpa [ok] using q.verified
    | cons r xs ih =>
      have hs : ((a == r.first) = true ∧ checked r = true) ∧ fits r.past b xs = true := by
        simpa only [fits,Bool.and_eq_true] using ok
      change fits a c (r :: (xs ++ q.rows)) = true
      simp only [fits,Bool.and_eq_true]
      exact ⟨hs.1, ih hs.2⟩⟩
end TaxLaw.FilingCredit

import TaxLaw.OpenIncome
namespace TaxLaw.OrdinaryBase
open Lean
open Lists
def brackets (slots : List Nat) (value : Nat → Int) : Evidence :=
  ⟨some true,.amounts 1 (slots.map (fun i => (i,value i)))⟩
theorem listed_sum (ps : List Nat) (f : Nat → Int) (h : 2 ≤ ps.length) :
    Lists.read (.quantity .sum) ps (brackets ps f) =
       .resolved (.amount ⟨(ps.map f).sum,1⟩) := by
  simp [Lists.read,brackets,Values.positions,Operator.arityOk,h,select,List.map_map,Function.comp_def]
  cases ps with
  | nil => simp at h
  | cons a bs =>
    cases bs with
    | nil => simp at h
    | cons b xs => simp [amount,Int.add_assoc]

-- Entries carry an independently identified source code and allowed
-- amount. A statutory category has one column even with many entries.
def atPosition (i : Nat) (x : Nat × Int) := if i = x.1 then x.2 else 0
def column (rows : List (Nat × Int)) (i : Nat) := (rows.map (atPosition i)).sum

theorem apportioned_once (ids : List Nat) (nd : ids.Nodup) (t : Nat × Int) :
    (ids.map (fun i => atPosition i t)).sum = if t.1 ∈ ids then t.2 else 0 := by
  induction ids with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨k,l⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih l,List.mem_cons]
    unfold atPosition; grind
theorem column_change (ids : List Nat) (q : Nat × Int) (xs : List (Nat × Int)) :
    (ids.map (column (q::xs))).sum =
     (ids.map (fun i => atPosition i q)).sum + (ids.map (column xs)).sum := by
  induction ids with
  | nil => simp
  | cons a ids ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [column,List.map_cons,List.sum_cons]
    omega
theorem no_lost_entry (ids : List Nat) (xs : List (Nat × Int)) (nd : ids.Nodup)
    (covered : ∀ t ∈ xs, t.1 ∈ ids ∨ t.2 = 0) :
    (ids.map (column xs)).sum = (xs.map Prod.snd).sum := by
  induction xs with
  | nil =>
    have z : column [] = fun _ => 0 := rfl
    simp only [z]
    clear nd covered
    induction ids <;> simp_all
  | cons u ys ih =>
    have one := covered u (by simp)
    have tail : ∀ t ∈ ys, t.1 ∈ ids ∨ t.2 = 0 := fun i h => covered i (by simp [h])
    simp only [column_change,apportioned_once ids nd,ih tail,List.map_cons,List.sum_cons]
    grind
end TaxLaw.OrdinaryBase

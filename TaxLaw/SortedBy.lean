import Std
namespace TaxLaw.SortedBy
variable {α : Type}
-- Structural recursion for small ledgers replayed by the kernel.
def insert (key : α → Nat) (v : α) : List α → List α
  | [] => [v]
  | x::xs => if key v ≤ key x then v::x::xs else x::insert key v xs

def oldest (key : α → Nat) : List α → List α
  | [] => []
  | v::vs => insert key v (oldest key vs)

private theorem insert_keeps (key : α → Nat) (v : α) (p : List α) :
    (v::p).Perm (insert key v p) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [insert]; split
    · rfl
    · exact (List.Perm.swap x v xs).trans (ih.cons x)

private theorem sortedInsert (key : α → Nat) (v : α) (p : List α)
    (ok : p.Pairwise (fun x y => key x ≤ key y)) :
    (insert key v p).Pairwise (fun x y => key x ≤ key y) := by
  induction p with
  | nil => simp [insert]
  | cons x xs ih =>
    simp only [List.pairwise_cons] at ok
    simp only [insert]
    split
    · simp only [List.pairwise_cons,List.mem_cons]; grind
    · have perm := (insert_keeps key v xs).symm
      rw [List.pairwise_cons]
      refine ⟨?_,ih ok.2⟩
      intro a h
      have either := (perm.mem_iff).mp h
      simp only [List.mem_cons] at either
      grind

theorem chronological (key : α → Nat) (prior : List α) :
    prior.Perm (oldest key prior) ∧ (oldest key prior).Pairwise (fun x y => key x ≤ key y) := by
  induction prior with
  | nil => simp [oldest]
  | cons v p ih =>
    exact ⟨(ih.1.cons v).trans (insert_keeps key v (oldest key p)),sortedInsert key v (oldest key p) ih.2⟩

end TaxLaw.SortedBy

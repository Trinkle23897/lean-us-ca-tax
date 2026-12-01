import TaxLaw.ReviewFederalBasics

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

variable {α : Type}

/-- Structural recursion permits kernel evaluation of concrete observations
    with equal keys. Compiled evaluation uses Lean's stable merge sort. -/
def insertByKey (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByKey key x ys

def sortedByKey (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortedByKey key xs)

def mergeByKey (key : α → Nat) (items : List α) :=
  items.mergeSort (fun a b => key a ≤ key b)

theorem insert_at_boundary (key : α → Nat) (x : α) (l r : List α)
    (hl : ∀ y ∈ l, key y < key x) (hr : ∀ y ∈ r, key x ≤ key y) :
    insertByKey key x (l ++ r) = l ++ x :: r := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons y ys => simp [insertByKey, hr y (by simp)]
  | cons y ys ih =>
    have hx : ¬key x ≤ key y := Nat.not_le.mpr (hl y (by simp))
    simp [insertByKey, hx, ih (fun z hz => hl z (by simp [hz]))]

@[csimp]
theorem sorted_by_key_eq : @sortedByKey = @mergeByKey := by
  funext α key xs
  let le : α → α → Bool := fun a b => key a ≤ key b
  have tr : ∀ a b c, le a b → le b c → le a c := by simp [le]; omega
  have tot : ∀ a b, le a b || le b a := by simp [le]; omega
  change sortedByKey key xs = xs.mergeSort le
  induction xs with
  | nil => simp [sortedByKey]
  | cons x xs ih =>
    obtain ⟨l,r,hx,hs,hl⟩ := List.mergeSort_cons tr tot x xs
    have pair := List.pairwise_mergeSort tr tot (x :: xs)
    rw [hx, List.pairwise_append, List.pairwise_cons] at pair
    rw [sortedByKey, ih, hs, hx]
    apply insert_at_boundary
    · simpa [le] using hl
    · simpa [le] using pair.2.1.1

end TaxLaw.ReviewFederal

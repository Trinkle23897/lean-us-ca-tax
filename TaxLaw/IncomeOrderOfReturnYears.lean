import TaxLaw.PartialTaxOnTrustIncome
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Increase insertReturn incomeOrder)
def byIncome (x y : Increase) := x.baseIncomeFlooredAtZero ≤ y.baseIncomeFlooredAtZero

theorem inserting_preserves_years (x : Increase) (ys : List Increase) :
    (insertReturn x ys).Perm (x::ys) := by
  induction ys with
  | nil => rfl
  | cons y more ih =>
    unfold insertReturn
    split
    · rfl
    · exact (ih.cons _).trans (.swap ..)

theorem inserting_by_income (x : Increase) (ys : List Increase) (h : ys.Pairwise byIncome) :
    (insertReturn x ys).Pairwise byIncome := by
  induction ys with
  | nil => simp [insertReturn]
  | cons y rest ih =>
    rw [List.pairwise_cons] at h
    unfold insertReturn
    split
    · rename_i low
      rw [List.pairwise_cons]
      refine ⟨?_,List.pairwise_cons.mpr h⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | k
      · exact low
      · exact Nat.le_trans low (h.1 _ k)
    · rename_i high
      rw [List.pairwise_cons]
      refine ⟨?_,ih h.2⟩
      intro w hw
      have old := (inserting_preserves_years x rest).mem_iff.mp hw
      rcases List.mem_cons.mp old with rfl | k
      · unfold byIncome;omega
      · exact h.1 _ k

theorem exclude_only_extreme_income_years (xs : List Increase) :
    (incomeOrder xs).Pairwise byIncome ∧ (incomeOrder xs).Perm xs ∧
    (xs.length=5 → (TrustIncome.middle xs).length=3) := by
  have perm : (incomeOrder xs).Perm xs := by
    induction xs with
    | nil => rfl
    | cons y more ih => exact (inserting_preserves_years y _).trans (ih.cons _)
  have order : (incomeOrder xs).Pairwise byIncome := by
    clear perm
    induction xs with
    | nil => simp [incomeOrder]
    | cons y more ih => exact inserting_by_income y _ ih
  exact ⟨order,perm,by intro count; simp [TrustIncome.middle,perm.length_eq,count]⟩
end TaxLaw.FiduciaryLaw

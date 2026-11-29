import TaxLaw.RefigureCurrent
namespace TaxLaw.Assess
open Lean
open TaxCode.Individual
private theorem steps_gain (f : Filing) (x y : Nat) (h : x ≤ y) : steps24 f x ≤ steps24 f y := by
   unfold steps24
   exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h)
         (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _))

private theorem schedule_gain (f : Filing) (x y : Nat) (h : x ≤ y) :
    Elections.historicalCents .base24 f x ≤ Elections.historicalCents .base24 f y := by
  have more (ts : List (Nat × Nat)) :
      (ts.map (fun (a,b) => (x-a)*b)).sum ≤ (ts.map (fun (a,b) => (y-a)*b)).sum := by
    induction ts with
    | nil => simp
    | cons p ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _)) ih
  exact Nat.add_le_add (Nat.mul_le_mul_left 10 h) (more _)

private theorem place_gain (s : Bool) (f : Filing) (x y : Int) (h : x ≤ y) :
   table24 s f x ≤ table24 s f y := by
  have rep := ordered_place s h
  unfold table24 tax24At
  cases s
  · have plus := steps_gain f (priorPlace false x).toNat (priorPlace false y).toNat (by omega)
    simp;omega
  · have ok : California.continuousSteps (bands24 f) := by cases f <;> decide +kernel
    exact California.schedule_monotone _ ok rep

theorem prior_monotone (state : Bool) (f : Filing) (x y : Nat) (h : x ≤ y) :
    ordinary24 state f x ≤ ordinary24 state f y := by
  have lower (s : Bool) (a b : Nat) (k : a ≤ b) :
    (table24 s f a).toNat ≤ (table24 s f b).toNat := by
      have hh := place_gain s f a b (by omega);omega
  have upper (a b : Nat) (k : a ≤ b) :
     (Elections.historicalCents .base24 f a+50)/100 ≤ (Elections.historicalCents .base24 f b+50)/100 := by
       have hh := schedule_gain f a b k;omega
  cases state
  · simp only [ordinary24,Bool.false_or,decide_eq_true_eq]
    by_cases hi : y < 100000
    · simp only [hi,show x < 100000 by omega,↓reduceIte];exact lower false x y h
    by_cases lo : x < 100000
    · have cross : (table24 false f 99999).toNat ≤ (Elections.historicalCents .base24 f 100000+50)/100 := by
        cases f <;> decide +kernel
      simp only [hi,lo,↓reduceIte]
      exact Nat.le_trans (lower false x 99999 (by omega))
        (Nat.le_trans cross (upper 100000 y (by omega)))
    · simp only [hi,lo,↓reduceIte];exact upper x y h
  · exact lower true x y h

theorem exclusion_decreases (q : PaidBack) (s : Bool) :
    (earlier s q).adjustedTax ≤ (earlier s q).reportedTax := by
  apply Nat.sub_le_sub_right
  apply prior_monotone
  unfold afterExclusion
  omega
end TaxLaw.Assess

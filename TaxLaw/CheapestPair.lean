import TaxLaw.PairedRepayment
namespace TaxLaw.Assess
open Lean
open Personal
theorem order_paid (q : PaidBack) (a b : Output) (x : incomeOnly a) (y : incomeOnly b) :
    (pick q a b).netUS = netSide (issue false q a b) ∧
    (pick q a b).netCA = netSide (issue true q a b) := by
  have fields (s) : (issue s q a b).without2025Deduction = taxAt s a ∧
      (issue s q a b).with2025Deduction = taxAt s b := ⟨rfl,rfl⟩
  simp only [incomeOnly,Bool.and_eq_true,beq_iff_eq] at x y
  unfold pick netSide
  dsimp only;constructor <;> split <;> grind

def BothLaws (q : PaidBack) (a b : Output) (r : CreditReturn) :=
  EntitledTo false (twoYears false q a b) r.federal.legalOrder ∧
  EntitledTo true (twoYears true q a b) r.state.legalOrder ∧
  r.totalAfterBothPayments = r.netUS + r.netCA ∧
  (∀ u c, r.totalAfterBothPayments ≤ accepts false q a b u + accepts true q a b c)

theorem four_methods (q : PaidBack) (a b : Output) (okA : incomeOnly a) (okB : incomeOnly b) :
    BothLaws q a b (pick q a b) := by
  have laws (s) := (specified_treatment s _ _).1 (matches_sections s q a b)
  refine ⟨laws false,laws true,rfl,?_⟩
  obtain ⟨x,y⟩ := order_paid q a b okA okB
  intro u c
  change (pick q a b).netUS + (pick q a b).netCA ≤ _
  rw [x,y,best_side,best_side]
  cases u <;> cases c <;> omega

private theorem passed (x : Input) (p : Prepared) (t a : Output)
    (h : checkOutput x p t = .ok a) : t = a := by
  unfold checkOutput at h;dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases k : California.checkState p.stateHousehold p.state x.base.californiaItemize t.california <;>
    simp [k,Bind.bind,Except.bind] at h
  exact Except.ok.inj h
theorem refigured_together (q : PaidBack) (r : CreditReturn)
   (ran : restoredHousehold q = .ok r) :
   ∃ p, prepare q.household = .ok p ∧
     BothLaws q (compute q.household p) (currentWith q p) r := by
  unfold restoredHousehold at ran
  cases allowed : supportedPay q <;> simp [allowed,Bind.bind,Except.bind] at ran
  cases h : prepare q.household with
  | error m => simp [h] at ran
  | ok p =>
    refine ⟨p,rfl,?_⟩
    cases a : checkOutput q.household p (compute q.household p) with
    | error m => simp [h,a] at ran
    | ok u =>
      cases b : checkOutput q.household (stateWith q p) (currentWith q p) with
      | error m => simp [h,a,b] at ran
      | ok v =>
        simp [h,a,b] at ran
        cases l : incomeOnly u <;> cases k : incomeOnly v <;>
          simp [l,k,Pure.pure,Except.pure] at ran
        subst r
        rw [passed _ _ _ _ a,passed _ _ _ _ b]
        exact four_methods _ _ _ l k
end TaxLaw.Assess

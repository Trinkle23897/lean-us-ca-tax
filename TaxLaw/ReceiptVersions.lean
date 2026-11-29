import TaxLaw.DivorceInclusions
namespace TaxLaw.ReceiptsLaw
open Lean
def recentIncome := [Code.afterFloor,.capFuture,.afterChange,.pensions,.stateFloor,.statePensions,.afterS]
def earlierIncome := [Code.beforeFloor,.beforeCap,.priorDividend,.earlierPensions,.previousFloor,.earlierCalifornia,.previousS]
def Revisions (x : Floor) (y : Definitions.Overall) (z : Listed.Deemed) :=
  let late := {y with year:=2026}
  let d := if z.domesticElectingForeignCredit && !z.section245or245A then z.a+z.dBeforeLimit else 0
  let b := if z.domesticElectingForeignCredit && !z.section245or245A then z.b else 0
  Gives .beforeFloor (.floor x) (.floor (allowedBy67 false false x)) ∧
  Gives .afterFloor (.floor x) (.floor (allowedBy67 false true x)) ∧
  Gives .stateFloor (.floor x) (.floor (allowedBy67 true false x)) ∧
  Gives .previousFloor (.floor x) (.floor (allowedBy67 true false x)) ∧
  Gives .beforeCap (.lastLimit {y with year:=2025}) (.lastLimit 0) ∧
  Gives .capFuture (.lastLimit late) (.lastLimit (if y.individual then Definitions.laterReduction37ths late else 0)) ∧
  Gives .priorDividend (.foreign {z with year:=2025}) (.foreign (d+b)) ∧
  Gives .afterChange (.foreign {z with year:=2026}) (.foreign d)
theorem before_and_after (x : Floor) (y : Definitions.Overall) (z : Listed.Deemed) :
 Revisions x y z := by
 let d := if z.domesticElectingForeignCredit && !z.section245or245A then z.a+z.dBeforeLimit else 0
 let b := if z.domesticElectingForeignCredit && !z.section245or245A then z.b else 0
 have h : gross78 false {z with year:=2025} = some (d+b) := by
   simp [full_not_discounted,d,b];grind
 have g : gross78 true {z with year:=2026} = some d := by simp [full_not_discounted,d];grind
 have f : reductionNumerator true {y with year:=2026} =
   some (if y.individual then Definitions.laterReduction37ths {y with year:=2026} else 0) := by
   simp [reductionNumerator]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [entered]
 · rfl
 · rfl
 · rfl
 · rfl
 · rfl
 · exact liftRule Reply.lastLimit f
 · exact liftRule Reply.foreign h
 · exact liftRule Reply.foreign g
-- Equality limited to early withdrawal amounts, not the complete
-- lifetime or timing provisions of §72.
def Overlap (w : Early.Withdrawal) (v : Penalty) :=
 (Gives .pensions (.withdrawal w) (.withdrawal v) ↔ Gives .earlierPensions (.withdrawal w) (.withdrawal v)) ∧
 (Gives .statePensions (.withdrawal w) (.withdrawal v) ↔ Gives .earlierCalifornia (.withdrawal w) (.withdrawal v)) ∧
 Gives .afterS (.entity .after1371f) (.entity .inapplicable) ∧
 Gives .previousS (.originalS .s) (.originalS .federalSubjectToOverrides)
theorem payment_overlap (w : Early.Withdrawal) (v : Penalty) : Overlap w v := by
 simp only [Overlap,entered]
 exact ⟨Iff.rfl,Iff.rfl,rfl,rfl⟩
end TaxLaw.ReceiptsLaw

import TaxLaw.Households
import TaxLaw.Return

/-! 2025 年夫妻合报，全年加州居民，工资合计 $100,000。
    除教师费用明细外，沿用 Cases.teach 的合成家庭。 -/
namespace TaxLaw.TeacherSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

structure Taxes where
  usAGI : Int
  caAGI : Int
  federal : Int
  california : Int
  joint : Int
  deriving DecidableEq, Lean.ToJson

def request (hours dollars : Nat) : Return :=
  let head : Educator.Teacher := ⟨true, hours, dollars, 0⟩
  let spouse : Educator.Teacher := ⟨true, 900, 600 - dollars, 0⟩
  {income := {Cases.teach false with educators := some ⟨head,some spouse⟩}}

def actual (hours dollars : Nat) : Option Taxes :=
  (file (request hours dollars)).toOption.map fun r =>
    let t := r.owner
    ⟨t.federal.line.agi, t.california.source.agi, t.federal.line.netTax, t.california.netTax, t.netTax⟩

-- 本户每跨一个 $50 的联邦税表档，税额减少 $6。
def expected (d : Nat) : Option Taxes :=
  let federal := 7746 - 6 * (((d : Int) + 49) / 50)
  some ⟨100000 - (d : Int), 100000, federal, 2080, federal + 2080⟩

private def checkedAt (x : Nat) : Bool :=
  decide (actual 900 x = expected (300 + min x (600 - x)) ∧
          actual 899 x = expected (min 300 (600 - x)))

private theorem checked : (List.range 601).all checkedAt := by decide +kernel

-- 学校及职务均合格，支出未经报销。第一人的工时为 900 或 899，第二人为 900。
-- 金额只是两人实际支付额的假设，不能把费用随意记在另一人名下。
theorem every_split (x : Nat) (hx : x ≤ 600) :
    actual 900 x = expected (300 + min x (600 - x)) ∧
    actual 899 x = expected (min 300 (600 - x)) := by
  exact of_decide_eq_true (List.all_eq_true.mp checked x (List.mem_range.mpr (by omega)))

-- 税表按档计税。本户达到最低税额的分法不止 300 / 300 一种。
theorem bounds (x : Nat) (hx : x ≤ 600) :
    ∃ t, actual 900 x = some t ∧ t.california = 2080 ∧
      9754 ≤ t.joint ∧ t.joint ≤ 9790 ∧
      (t.joint = 9754 ↔ 251 ≤ x ∧ x ≤ 349) := by
  rw [(every_split x hx).1]
  unfold expected
  refine ⟨_, rfl, rfl, ?_⟩
  dsimp
  omega

theorem missed_threshold (x : Nat) (hx : x ≤ 600) :
    ∃ t, actual 899 x = some t ∧ t.california = 2080 ∧
      9790 ≤ t.joint ∧ t.joint ≤ 9826 ∧ (t.joint = 9826 ↔ x = 600) := by
  rw [(every_split x hx).2]
  unfold expected
  refine ⟨_, rfl, rfl, ?_⟩
  dsimp
  omega

theorem one_hour :
    (actual 899 300).map Taxes.joint = some 9790 ∧
    (actual 900 300).map Taxes.joint = some 9754 := by
  obtain ⟨yes, no⟩ := every_split 300 (by decide)
  rw [yes,no]
  decide +kernel

end TaxLaw.TeacherSplit

import TaxLaw.EarnedRows
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

theorem outside_table (k : Nat) (j : Bool) (x : Int) (h : x < 1 ∨ 68700 ≤ x) :
    D.eicTable k j x = 0 := by
  have hc : (D.eicParams k).co j ≤ 68700 := by
    cases j <;> match k with
    | 0 | 1 | 2 | _+3 => simp [D.eicParams,D.EicParams.co]
  have gate : x ≤ 0 ∨ (D.eicParams k).co j ≤ x := by omega
  simp [D.eicTable,D.eicTab,gate]

/-- No missing cell may be silently turned into a zero. -/
def lookup (k : Nat) (joint : Bool) (x : Int) : Option Int :=
  if 1 ≤ x ∧ x < 68700 then read k joint x printed.rows else some 0

theorem publication596 (k : Nat) (j : Bool) (x : Int) :
    lookup k j x = some (D.eicTable k j x) := by
  unfold lookup
  split
  · rename_i h
    exact through_last _ _ _ printed.verified k j x h.1 h.2
  · rw [outside_table k j x (by omega)]

def worksheetA (k : Nat) (j : Bool) (earned agi : Int) : Option Int := do
  let first ← lookup k j earned
  if agi < (D.eicParams k).thr j then return first
  return min first (← lookup k j agi)

theorem public_worksheet (k : Nat) (j : Bool) (e a : Int) :
    worksheetA k j e a = some (D.eicWorksheet k j e a) := by
  simp [worksheetA,publication596,D.eicWorksheet]
  split <;> rfl

structure Band where
  employmentChildren : Nat
  caChildren : Nat
  joint : Bool
  earnedUS : Int
  earnedCA : Int
  agi : Int
  deriving ToJson, FromJson, Repr

structure TableLines where
  federal : Option Int
  state : Int
  deriving ToJson, DecidableEq, Repr

def band (x : Band) : TableLines :=
  ⟨worksheetA x.employmentChildren x.joint x.earnedUS x.agi,California.calEITC x.earnedCA x.agi x.caChildren⟩

theorem table_link (k n : Nat) (j : Bool) (e w a : Int) :
    band ⟨k,n,j,e,w,a⟩ =
      ⟨some (D.eicWorksheet k j e a),California.calEITC w a n⟩ := by
  unfold band
  rw [public_worksheet]

-- California includes the upper multiple of $50. The IRS
-- treats that same amount as the start of the next band.
set_option maxRecDepth 100000 in
theorem fifty_dollars :
    lookup 1 false 49 = some 9 ∧ lookup 1 false 50 = some 26 ∧
    California.earnedTable 49 1 = California.earnedTable 50 1 ∧
    California.earnedTable 50 1 ≠ California.earnedTable 51 1 := by
  rw [publication596,publication596]
  decide +kernel

theorem last_three_dollars :
    lookup 2 true 64429 = some 3 ∧ lookup 2 true 64430 = some 0 ∧
    lookup 3 true 68674 = some 3 ∧ lookup 3 true 68675 = some 0 := by
  simp only [publication596]
  decide +kernel
end TaxLaw.FilingCredit

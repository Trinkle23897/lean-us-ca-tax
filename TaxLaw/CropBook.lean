import TaxLaw.CropNotice
namespace TaxLaw.Growers
open Lean
open TaxCode.Individual

structure Costs where
  expensesIncludingAdjustments : Nat
  wagesInExpenses : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

-- §1.199A-7(f)(2). Ratable safe harbor *under* threshold, or
-- an independently supported reasonable allocation. Expenses
-- here include the §164(f) deduction allocable to the activity.
def ratio (part whole n : Nat) := (part*n+whole/2)/whole
def assigned (qual all : Nat) (paid : Costs) (directAllocation : Option Costs) : Costs :=
  directAllocation.getD ⟨ratio qual all paid.expensesIncludingAdjustments,ratio qual all paid.wagesInExpenses⟩

def proper (all payments : Nat) (paid assignedPart : Costs) :=
  payments ≤ all && assignedPart.expensesIncludingAdjustments ≤ paid.expensesIncludingAdjustments &&
    assignedPart.wagesInExpenses ≤ paid.wagesInExpenses &&
    assignedPart.wagesInExpenses ≤ assignedPart.expensesIncludingAdjustments &&
    paid.wagesInExpenses-assignedPart.wagesInExpenses ≤
      paid.expensesIncludingAdjustments-assignedPart.expensesIncludingAdjustments &&
    (payments != 0 || assignedPart == ⟨0,0⟩) && (payments != all || assignedPart == paid)

def earnings (all : Nat) (cost : Costs) : Int := (all:Int)-cost.expensesIncludingAdjustments

theorem allocated_once (all qual : Nat) (paid part : Costs) (h : proper all qual paid part) :
    let rest : Costs := ⟨paid.expensesIncludingAdjustments-part.expensesIncludingAdjustments,
      paid.wagesInExpenses-part.wagesInExpenses⟩
    earnings qual part + earnings (all-qual) rest = earnings all paid ∧
      part.wagesInExpenses+rest.wagesInExpenses = paid.wagesInExpenses ∧
      (qual = 0 → part = ⟨0,0⟩) := by
  simp [proper] at h
  simp only [earnings]; grind

def block (all qual : Nat) (paid part : Costs) (assets : List QBI.Asset) : QBI.Block :=
  let u := {QBI.ordinary 1 (earnings all paid) paid.wagesInExpenses with
    grossAll := all, assets}
  ⟨[u],none,(earnings qual part).toNat,part.wagesInExpenses⟩

def book (b : QBI.Block) (award : Nat) : QBI.Account :=
  {QBI.empty with columns := [b],cooperativeDPADNotified := award}

theorem same_reduction (f : Filing) (ti cg a b : Nat) (u : QBI.Block) :
    let x := QBI.worksheet f ti cg (book u a)
    let y := QBI.worksheet f ti cg (book u b)
    x.underA = y.underA ∧ x.allocation = y.allocation ∧
    x.cooperativeG = min a (ti-x.underA) ∧
    x.total ≤ ti ∧
    (a ≥ ti-x.underA → x.total = ti) := by
  intro x y
  have h := QBI.cap_before_cooperative f ti cg (book u a)
  change x.total = _ ∧ x.total ≤ ti ∧ _ at h
  have g : x.cooperativeG = min a (ti-x.underA) := rfl
  exact ⟨rfl,rfl,g,h.2.1,by grind⟩

theorem after_wages (f : Filing) (ti loss : Nat) (b : QBI.Block) :
    let d := QBI.column f ti (QBI.consolidate f ti b) loss
    d.eligible = d.afterWageAndProperty-min ((b.patronIncome*9+50)/100) ((b.patronWages+1)/2) ∧
    (b.patronWages = 0 → d.eligible = d.afterWageAndProperty) := by
  intro d
  have h : d.eligible = d.afterWageAndProperty-min ((b.patronIncome*9+50)/100) ((b.patronWages+1)/2) := rfl
  exact ⟨h,by intro z; rw [h,z]; simp⟩

-- §1.199A-7(g)(1),(2); this low-income arithmetic is year-invariant
-- below the threshold. The totals already include all adjustments.
def adjusted (wages : Bool) :=
  let cost : Costs := ⟨200000,if wages then 50000 else 0⟩
  let allocated : Costs := ⟨90000,if wages then 25000 else 0⟩
  QBI.worksheet .mfj 75000 0 (book (block 250000 100000 cost allocated []) 1000)

theorem patrons_examples :
    (adjusted true).underA = 9100 ∧ (adjusted true).total = 10100 ∧
    (adjusted false).underA = 10000 ∧ (adjusted false).total = 11000 ∧
    (adjusted false).cooperativeG = 1000 := by decide +kernel
end TaxLaw.Growers

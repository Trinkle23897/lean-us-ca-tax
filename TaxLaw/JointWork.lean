import TaxLaw.Wages

namespace TaxLaw.SE
open TaxCode.Individual Lean

-- §1402(a)(5),(17), §761(f). The operator and respective net
-- distributive shares are factual. A single qualified trade here.
-- The two income tax bases are for a joint return. No partnership
-- return, losses or optional Schedule SE methods in this adapter.
inductive Allocation where
  | first | spouse
  | venture (bothOnlyOwnersBothMaterialBothElect : Bool) (profitToSpouse : Nat)
  deriving Repr, ToJson, FromJson

structure Work where
  operation : Allocation
  grossReceipts : Nat
  treatedAsCAEmployeeNoExpenses : Bool
  deriving Repr, ToJson, FromJson

def share (total : Nat) : Allocation → Option Nat
  | .first => some 0
  | .spouse => some total
  | .venture qualifies n => if qualifies && n ≤ total then some n else none

structure Schedule where
  profit : Nat
  medicare10k : Int
  social10k : Int
  tax : Int
  half : Int
  deriving Repr, ToJson, DecidableEq

def employee (profit : Nat) (w : Wages.W2) : Schedule :=
  ⟨profit, A.seIncome10k profit,A.oasdiBase10k profit w.oasdi,
    A.seTaxCore profit w.oasdi,A.halfSeTaxCore profit w.oasdi⟩

def earned (s : Schedule) := (s.profit:Int) - s.half

structure Earnings where
  first : Schedule
  spouse : Schedule
  additionalMedicare : Int
  employeeAddback : Nat
  grossReceipts : Nat
  caEmployee : Bool
  deriving Repr, ToJson, DecidableEq

def compute (w : Wages.Earners) (total n : Nat) (j : Work) : Earnings :=
  let a := employee (total-n) w.first
  let b := employee n w.spouse
  let med := A.additionalMedicareCore .mfj (Wages.medicare w) (a.medicare10k+b.medicare10k)
  let ca := j.treatedAsCAEmployeeNoExpenses
  ⟨a,b,med,if ca then (a.half+b.half).toNat else 0,j.grossReceipts,ca⟩

def tax (e : Earnings) := e.first.tax+e.spouse.tax
def adjustment (e : Earnings) := e.first.half+e.spouse.half

theorem operator_tax (w : Wages.Earners) (profit n : Nat) (j : Work) (h : n ≤ profit) :
    let e := compute w profit n j
    e.first.profit+e.spouse.profit = profit ∧
    tax e = A.seTaxCore (profit-n:Nat) w.first.oasdi + A.seTaxCore n w.spouse.oasdi := by
  exact ⟨Nat.sub_add_cancel h,rfl⟩

theorem first_base_no_spill (a b c : Wages.W2) (profit n : Nat) (j : Work) :
    (compute ⟨a,c⟩ profit n j).spouse = (compute ⟨b,c⟩ profit n j).spouse := rfl

theorem separate_floor (w : Wages.W2) (p : Nat) (low : p ≤ 433) : (employee p w).tax = 0 := by
  unfold employee A.seTaxCore A.oasdiBase10k A.seIncome10k A.nese10k roundDollar
  dsimp only; split <;> omega

-- A projection for AGI, IRA compensation, earned income and
-- dependent-care limits. Wages here denote earned compensation;
-- never use this projection as a W-2 / FICA / 8959 base.
def incomeProjection (h : Household) (e : Earnings) : Household :=
  let net := earned e.first + earned e.spouse
  {h with seIncome := 0, wages := h.wages+net,
          wagesSpouse := h.wagesSpouse+earned e.spouse, qbi := h.qbi+net}

theorem earned_once (h : Household) (w : Wages.Earners) (profit n : Nat) (j : Work)
    (hn : n ≤ profit) :
    let e := compute w profit n j
    let k := incomeProjection h e
    k.wages = h.wages+(profit:Int)-adjustment e ∧
    k.qbi = h.qbi+(profit:Int)-adjustment e ∧ k.seIncome = 0 := by
  have eq := (operator_tax w profit n j hn).1
  dsimp only [incomeProjection,earned,adjustment]
  omega

def state (c : California.Facts) (e : Earnings) : California.Facts :=
  let b : Option California.BusinessAMT := if e.caEmployee then none else
    some {grossReceipts := e.grossReceipts,taxableBusinessIncome := earned e.first+earned e.spouse}
  {c with preferences := {c.preferences with business := b},
          adjustments := {c.adjustments with otherAdditions := c.adjustments.otherAdditions + e.employeeAddback}}

theorem employee_difference (c : California.Facts) (h : Household) (e : Earnings) (agi ss : Int) :
    California.stateAGI h (state c e).adjustments agi ss =
      California.stateAGI h c.adjustments agi ss + e.employeeAddback := by
  simp only [state,California.stateAGI]; omega

def prepare (h : Household) (c : California.Facts) (wages : Option Wages.Earners) (j : Work) :
    Except String Earnings := do
  let some w := wages | throw "Two W-2 bases required, including explicit zero for a nonemployee"
  if h.filing != .mfj || c.residence.source?.isSome || h.canBeClaimedAsDependent || c.spouseDependent ||
    h.seIncome < 0 || j.grossReceipts < h.seIncome || h.qbi != 0 || c.preferences.business.isSome then
    throw "Use one fully taxable nonnegative qualified business, joint California residents and no duplicate Schedule P or QBI"
  if j.treatedAsCAEmployeeNoExpenses && (j.grossReceipts != h.seIncome.toNat ||
    (match j.operation with | .venture .. => true | _ => false)) then
    throw "California employee reclassification needs one worker and zero unreconciled expenses"
  let some n := share h.seIncome.toNat j.operation
    | throw "Verify §761(f) qualified venture election and the spouse's distributive share"
  return compute w h.seIncome.toNat n j

end TaxLaw.SE

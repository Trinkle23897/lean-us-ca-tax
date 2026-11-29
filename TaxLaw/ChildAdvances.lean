import TaxLaw.FamilyProof
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

-- §24(j). Use a shared denominator even when the MAGI reduction
-- leaves fractional dollars. Filing-year rounding is separate.
def protectionLimit : Filing → Nat
  | .mfj | .qss => 60000
  | .hoh => 50000
  | _ => 40000

structure Advance where
  paid7527A : Nat
  beforeReconciliation24 : Nat
  childrenForAdvances : Nat
  childrenForCredit : Nat
  filing : Filing
  magi : Int
  deriving ToJson, FromJson, Repr

structure Reconciliation where
  remainingCredit : Nat
  maximumProtection : Nat
  protectionNumerator : Nat
  additionalTaxNumerator : Nat
  denominator : Nat
  failureToReduceOrIncreaseIs6213b1Error : Bool
  deriving Repr, ToJson, DecidableEq

def protectionShare (threshold : Nat) (magi : Int) :=
  threshold - (magi - threshold).toNat

def reconcile (x : Advance) : Reconciliation :=
  let t := protectionLimit x.filing
  let children := x.childrenForAdvances-x.childrenForCredit
  let protective := 2000*children
  let allowance := protective*protectionShare t x.magi
  let owed := (x.paid7527A-x.beforeReconciliation24)*t-allowance
  ⟨x.beforeReconciliation24-x.paid7527A,protective,allowance,owed,t,
    (min x.paid7527A x.beforeReconciliation24 > 0 || owed > 0)⟩

theorem safe_harbor (t : Nat) (m : Int) :
    (m ≤ t → protectionShare t m = t) ∧
    ((t:Int) ≤ m ∧ m ≤ 2*t → (protectionShare t m : Int) = 2*t-m) ∧
    (2*(t:Int) ≤ m → protectionShare t m = 0) := by
  unfold protectionShare; omega

theorem advance_applied_once (x : Advance) :
    let r := reconcile x
    let gross := (x.paid7527A-x.beforeReconciliation24)*r.denominator
    0 < r.denominator ∧
    r.remainingCredit + min x.paid7527A x.beforeReconciliation24 = x.beforeReconciliation24 ∧
    r.additionalTaxNumerator + min gross r.protectionNumerator = gross ∧
    (r.remainingCredit > 0 → r.additionalTaxNumerator = 0) := by
  have pos : protectionLimit x.filing > 0 := by cases x.filing <;> decide
  unfold reconcile
  by_cases h : x.paid7527A ≤ x.beforeReconciliation24
  · simp [pos,Nat.sub_eq_zero_of_le h,Nat.min_eq_left h]; omega
  · dsimp; omega

theorem omission_treatment (x : Advance) :
    (reconcile x).failureToReduceOrIncreaseIs6213b1Error = true ↔
      (reconcile x).remainingCredit < x.beforeReconciliation24 ∨
      (reconcile x).additionalTaxNumerator > 0 := by
  simp only [reconcile,Bool.or_eq_true,decide_eq_true_eq]
  omega

-- No payment month authorized for 2025. The reconciliation formula
-- is also useful for reviewing a stipulated advance from an earlier year.
theorem no_2025_repayment (x : Advance) (paid : x.paid7527A = 0) :
    let r := reconcile x
    r.remainingCredit = x.beforeReconciliation24 ∧ r.additionalTaxNumerator = 0 ∧
      !r.failureToReduceOrIncreaseIs6213b1Error := by simp [reconcile,paid]

def illustrativeAdvance : Advance := ⟨3600,1500,2,1,.hoh,75000⟩

theorem halfway :
    reconcile illustrativeAdvance = ⟨0,2000,50000000,55000000,50000,true⟩ := by decide
end TaxLaw.FilingCredit

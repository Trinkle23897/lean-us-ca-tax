import TaxLaw.OwnersOfRefundableCredits
namespace TaxLaw.ConstructionLaw
open Lean
open California (Date)
structure PaidAfter where
 origin : Election3870
 receiveAs : Nat
 periodsAfter : Nat
 yearBegins : Date
 netTaxOpen : Nat
 otherDue : Nat
 sameOwnerNoAttemptToReassign : Bool
 deriving Repr,ToJson,FromJson
structure PaidCents where
 toTax : Nat
 toOtherBalances : Nat
 cash : Nat
 deriving Repr,DecidableEq,ToJson
def distribution (i : Nat) (x : PaidAfter) : PaidCents :=
 let installment := Conform.installment 0 x.periodsAfter i
 let tax := min installment (100*x.netTaxOpen)
 let other := min (installment-tax) (100*x.otherDue)
 ⟨tax,other,installment-tax-other⟩
def repealDate (later : Bool) := if later then 20371201 else 20341201
def window (later : Bool) (x : PaidAfter) :=
 x.yearBegins.valid && x.origin.tested.unit.year ≤ x.yearBegins.year &&
 x.yearBegins.stamp < repealDate later && x.sameOwnerNoAttemptToReassign &&
 3 ≤ x.periodsAfter && x.periodsAfter < 8
/-- Caller establishes the number of intervening taxable periods.
    Beginning before repeal is required here. No inference for late claims. -/
def payout (later company : Bool) (x : PaidAfter) : Option PaidCents := do
 let _ ← election later company x.origin
 if !window later x then none else
   let part ← x.origin.allOwnersInUnitOrder.find? (·.owner == x.receiveAs)
   if part.portionToConvert == 0 then none else
     some (distribution part.portionToConvert x)
def InOrder (x : PaidAfter) (i : Nat) (v : PaidCents) :=
  v.toTax=min (100*x.netTaxOpen) (20*i) ∧
  v.toOtherBalances=min (100*x.otherDue) (20*i-v.toTax) ∧
  v.cash+v.toTax+v.toOtherBalances=20*i
theorem pay_residue (later : Bool) (x : PaidAfter) (i : Nat)
    (h : window later x) (v : PaidCents) :
    distribution i x = v ↔ InOrder x i v := by
  have k : 3 ≤ x.periodsAfter ∧ x.periodsAfter < 8 := by simp [window] at h;grind
  cases v; simp [distribution,InOrder,Conform.installment,k]; omega

theorem individual_installment (later company : Bool) (x : PaidAfter) (v : PaidCents) :
    payout later company x=some v ↔
     window later x ∧ ∃ n, Converted later company x.origin n ∧
       ∃ s ∈ x.origin.allOwnersInUnitOrder,
         s.owner=x.receiveAs ∧ s.portionToConvert>0 ∧ InOrder x s.portionToConvert v := by
  simp only [←all_or_none]
  cases e : election later company x.origin with
  | none => simp [payout,e]
  | some n =>
    by_cases w : window later x <;> simp [payout,e,w]
    cases f : x.origin.allOwnersInUnitOrder.find? (·.owner == x.receiveAs) with
    | none => simp_all
    | some s =>
      have first := List.mem_of_find?_eq_some f
      have me := List.find?_some f
      have unique : ∀ a ∈ x.origin.allOwnersInUnitOrder, a.owner=x.receiveAs → a=s := by
        intro a ap am
        apply assignment_unique _ _ _ _ e a s ap first
        simp at me;grind
      have shape := pay_residue later x s.portionToConvert w v
      simp_all;grind
end TaxLaw.ConstructionLaw

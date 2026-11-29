import TaxLaw.CollectibleIncome
namespace TaxLaw.PersonalLaw
open Lean
open Investment TaxCode.Individual

def personalLimit : Filing → Nat
 | .mfj | .qss => 250000
 | .mfs => 125000
 | _ => 200000

theorem individual1411 (f : Filing) (agi : Int) (earned denied nii : Nat) :
    let modified := agi + max 0 ((earned:Int)-denied)
    let above := (modified-(personalLimit f:Int)).toNat
    Rules.Clauses (modified > personalLimit f) (nii < above)
      0 (dollars above) (dollars nii) (due (.filer f agi earned denied) nii) := by
  have h : A.niitThreshold f = (personalLimit f:Int) := by cases f <;> rfl
  have m : Investment.adjusted agi earned denied = agi+max 0 ((earned:Int)-denied) := by
    unfold Investment.adjusted; omega
  have zero : dollars 0 = 0 := by decide +kernel
  simp only [Rules.Clauses,due,exempt,base,Bool.false_eq_true,ite_false,m,h]
  grind

theorem rounding1411 (n : Nat) : dollars n = (38*(n:Int)+500)/1000 := by
  unfold dollars roundDollar; omega

theorem fiduciary1411 (agi : Int) (nii transfer : Nat) (exclusion : Bool) :
    due (.trust agi transfer exclusion) nii =
      if exclusion then 0 else dollars (min (nii-transfer) (agi-15650).toNat) := rfl

theorem passive_income (n : Nat) (g : Int) (s : Source) (p : Portfolio) :
    (includible (.business n s) ≠ 0 ↔ n ≠ 0 ∧ (s = .trading475 ∨ s = .passive469)) ∧
    (includible (.disposition g s) ≠ 0 ↔ g ≠ 0 ∧ s ≠ .activeOrdinary) ∧
    (includible (.receipt p n s) ≠ 0 ↔ n ≠ 0 ∧ s ≠ .activeOrdinary) := by
  cases s <;> simp [includible]

theorem allocate_deductions (ledger : Ledger) :
    let total := (ledger.entries.filter (!·.taxed1401b)).map (fun x => includible x.item)
    (net ledger : Int) = max 0 (total.sum - ledger.allowedAllocable) := by
  have eqn (xs : List Entry) :
      (xs.map income).sum = ((xs.filter (!·.taxed1401b)).map (fun x => includible x.item)).sum := by
    induction xs with
    | nil => rfl
    | cons a rest ih => cases h : a.taxed1401b <;> simp [List.map, h,income,ih]
  simp only [net,eqn]
  omega

theorem nonresident1411 (a : Nat) :
    due .nonresidentAlien a = 0 ∧ due .other a = 0 := by
  simp [due,exempt,base,dollars,roundDollar]
end TaxLaw.PersonalLaw

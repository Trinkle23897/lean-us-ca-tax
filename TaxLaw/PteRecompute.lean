import TaxLaw.PteJoint
namespace TaxLaw.PteLedger
open Lean
open Quoted
theorem no_untracked_transition (s : Status) (cs : List Lot) (r : Personal.Output) (z : Joint)
    (ok : personal s cs r = .ok z) : r.transition? = none := by
  unfold personal at ok
  cases k : r.transition?
  · rfl
  · simp [k,Bind.bind,Except.bind] at ok

/-- Follows the seller receipt and county tax through the checked
    calculation to the same federal form and a recomputed state form. -/
theorem final_worksheet (q : OwnerBill.Facts) (original : OwnerBill.Result)
    (st : Status) (cs : List Lot) (z : Joint) (ok : OwnerBill.file q = .ok original)
    (post : personal st cs original.final.income.taxes = .ok z) :
    ∃ x p, Personal.calculate x = .ok original.final.income.taxes ∧
      Personal.prepare x = .ok p ∧ p.opening = none ∧
      z.income = Personal.finish x {p with state := replacePte p.state z.account.eligibleAmount}
                                  original.final.income.taxes.federal := by
  obtain ⟨_,_,_,x,h,_,_,ad,_⟩ := OwnerBill.separate_liabilities _ _ ok
  obtain ⟨_,joint,_⟩ := OptionalSales.sales_to_income _ _ ad
  obtain ⟨_,_,_,_,_,_,found,_⟩ := OptionalSales.results _ _ joint
  obtain ⟨p,setup,same,n⟩ := Personal.final_worksheets _ _ found
  have fixed := n (no_untracked_transition _ _ _ _ post)
  refine ⟨_,p,found,setup,fixed,?_⟩
  rw [joint_recomputed _ _ _ _ fixed,same,(applied_once _ _ _ _ post).1]
end TaxLaw.PteLedger

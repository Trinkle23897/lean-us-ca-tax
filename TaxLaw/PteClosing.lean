import TaxLaw.PteReceipts
namespace TaxLaw.PteLedger
open Lean
open Quoted
open PassThrough
theorem cash_and_carry (x : Facts) (r : Combined) (ok : file x = .ok r) :
    let e := r.beforeCarry.entity
    let a := r.afterCarry.account
    e.electiveTax = current x.owner.company ∧
    e.federalOrdinaryAndQBI + x.owner.company.deductibleFranchiseTaxPaid +
        thisCashYear x.record.deposits = e.stateOrdinary ∧
    a.applied+a.lapsed+total Lot.available a.carry = e.californiaOwnerCredit+total Lot.available x.broughtForward ∧
    r.personalAndEntityIncomeTaxes + a.applied =
      r.beforeCarry.personalAndEntityIncomeTaxes + r.beforeCarry.final.income.taxes.california.creditsUsed.pte := by
  obtain ⟨assessed,matched,orig,post,bill⟩ := separated _ _ ok
  obtain ⟨_,_,la,ext,_,_,a⟩ := payment_evidence _ _ _ _ assessed
  simp only [canLink,Bool.and_eq_true,←a] at matched
  obtain ⟨_,elect,paid,_⟩ := admitted _ _ _ _ matched.1.1.1
  obtain ⟨_,_,sum,y,h,posted,_⟩ := OwnerBill.separate_liabilities _ _ orig
  obtain ⟨_,charge,equal,state,credit,_⟩ := OwnerBill.shareholder _ _ _ _ posted
  have key := Option.some.inj (charge.symm.trans elect)
  have split := (OwnerBill.traced _ _ orig).2.2.2.2.2.2.1
  obtain ⟨_,added,_,_,delta⟩ := applied_once _ _ _ _ post
  refine ⟨key,?_,?_,?_⟩
  · rw [← paid,Nat.add_assoc,state]
    exact equal
  · rw [added,credit,key]
    simp [claims,total,Nat.add_comm]
  · rw [bill,sum,split]
    omega

structure Audit where
  prior : Nat
  qualifiedNet : Nat
  record : Evidence
  deriving FromJson,ToJson,Repr

def audit (q : Audit) := check q.prior (StateOwner.amount q.qualifiedNet) q.record
end TaxLaw.PteLedger

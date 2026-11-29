import TaxLaw.OwnerPayments
namespace TaxLaw.OwnerBill
open Lean
open Quoted
open PassThrough

theorem paid (x : Personal.Input) (b : SoleBusiness) (r : Inclusion) (y : Personal.Input)
    (ok : includeBusiness x b = .ok (r,y)) :
    ∃ pte, electedTax b = some pte ∧ outlay b ≤ b.profitBeforeEntityStateTaxes ∧
      b.deductibleFranchiseTaxPaid ≤ franchised b ∧ b.deductiblePtePaid ≤ pte ∧
      postBusiness x b (franchised b) pte = (r,y) := by
  unfold includeBusiness at ok; dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i pte tax
  split at ok <;> try contradiction
  rename_i g
  refine ⟨pte,tax,?_,?_,?_,Except.ok.inj ok⟩ <;>
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at g <;>
    (try unfold outlay) <;> omega

theorem shareholder (x : Personal.Input) (b : SoleBusiness) (r : Inclusion) (y : Personal.Input)
    (ok : includeBusiness x b = .ok (r,y)) :
    r.franchise = franchised b ∧ electedTax b = some r.electiveTax ∧
    r.federalOrdinaryAndQBI+outlay b = b.profitBeforeEntityStateTaxes ∧
    r.stateOrdinary = b.profitBeforeEntityStateTaxes ∧ r.californiaOwnerCredit = r.electiveTax ∧
    y.base.household.otherIncome = x.base.household.otherIncome + r.federalOrdinaryAndQBI ∧
    y.base.california.adjustments.otherAdditions = x.base.california.adjustments.otherAdditions + outlay b ∧
    y.base.california.claims.pte = r.electiveTax := by
  obtain ⟨p,e,w,_,_,h⟩ := paid _ _ _ _ ok
  have f := congrArg Prod.fst h
  have t := congrArg Prod.snd h
  change _ = r at f
  change _ = y at t
  rw [←f,←t]
  refine ⟨rfl,e,?_,rfl,rfl,rfl,rfl,rfl⟩
  unfold outlay
  rw [←Nat.add_assoc]
  exact (business_deduction _ (franchised b) p _ _ w).1
end TaxLaw.OwnerBill

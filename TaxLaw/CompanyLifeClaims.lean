import TaxLaw.DeathBenefitACE
namespace TaxLaw.ProtectedLaw
open Lean
open Proceeds EnterpriseLaw
def CompanyWithPolicy (x : InsuredFirm) (v : InsurerPaid) : Prop :=
 paidOnDeath .federal x.policy=some v.usReceipt ∧
 paidOnDeath .corporateCA x.policy=some v.caReceipt ∧
 plusACE (taxesOnLife x v.caReceipt)=v.aceAddBack ∧
 v.result.tax.caBeforeLoss+v.caReceipt.excluded=100000+x.policy.lifeProceeds+x.policy.interest ∧
 v.result.tax.california.amti=v.result.tax.caBeforeLoss+v.aceAddBack.2 ∧
 v.result.tax.federal.beforeLoss+v.result.tax.caTaxDeductibleFederally+v.usReceipt.excluded
    =100000+x.policy.lifeProceeds+x.policy.interest ∧
 BothActs (afterPayment x v.usReceipt v.caReceipt) v.result

theorem both_income_bases (x : InsuredFirm) (v : InsurerPaid) (t : deathReturn x=.ok v) :
 CompanyWithPolicy x v := by
 unfold deathReturn at t
 dsimp only at t
 split at t
 · contradiction
 rename_i g
 obtain ⟨r,h,t⟩:=ExclusionLaw.successfulStep t
 split at t
 · contradiction
 rename_i a
 cases Except.ok.inj t
 have b:=both_corporate_taxes _ _ h
 have paid:=b.1.2.2.2.2.2.2.2.2.2.1
 let u:=proceeds .federal x.policy
 let c:=proceeds .corporateCA x.policy
 change r.tax.federal.beforeLoss + r.tax.caTaxDeductibleFederally =
          100000+(u.notExcluded+u.interestIncome:Int)+0+0 at paid
 have eu:=proceeds_bound x.policy .federal
 have ec:=proceeds_bound x.policy .corporateCA
 have k : complete x.policy := by simp at g;grind
 refine ⟨by simp [paidOnDeath,k],by simp [paidOnDeath,k],rfl,?_,?_,?_,b⟩ <;>
   dsimp only [u,c] at * <;> grind
end TaxLaw.ProtectedLaw

import TaxLaw.DepositoryReturn
namespace TaxLaw.BondLaw
open Lean
open EnterpriseLaw
def BothInterest (x : Depository) (v : BankTaxes) :=
 let r:=v.bothTaxes
 localBank x ∧ v.issueEligible=bankEligible (bankBond x) ∧
 bankExpense (bankPortfolio x)=some v.federalDenial ∧
 addCoupon ⟨r.attributed.doingUnder23101,x.bond.interest,taxableCoupon x⟩=
    some (some (x.bond.interest,v.interestAddedLine4)) ∧
 r.tax.caBeforeLoss=100000+x.bond.interest ∧
 r.tax.federal.beforeLoss+r.tax.caTaxDeductibleFederally=100000+taxableCoupon x+sumRatios v.federalDenial ∧
 BothActs (banking x v.federalDenial) r
theorem interest_and_expense (x : Depository) (v : BankTaxes) (ok : bankReturn x=.ok v) :
 BothInterest x v := by
 unfold bankReturn at ok
 obtain ⟨ready,ok⟩:=ProtectedLaw.acceptOnly ok
 cases h:bankExpense (bankPortfolio x) <;>simp only [h] at ok <;>try contradiction
 rename_i s
 obtain ⟨r,a,t⟩:=ExclusionLaw.successfulStep ok
 obtain ⟨g,t⟩:=ProtectedLaw.acceptOnly t
 cases Except.ok.inj t
 have b:=both_corporate_taxes _ _ a
 have paid:=b.1.2.2.2.2.2.2.2.2.2.1
 change r.tax.federal.beforeLoss+r.tax.caTaxDeductibleFederally=100000+(taxableCoupon x+sumRatios s:Int)+0+0 at paid
 have cap: taxableCoupon x≤x.bond.interest:=by unfold taxableCoupon;split <;>omega
 simp at g
 refine ⟨by simpa using ready,rfl,h,?_,g.2,?_,b⟩
 · apply (all_issuers _ _).mpr
   exact ⟨g.1,rfl,Nat.sub_add_cancel cap⟩
 · dsimp; omega
def noNotice : Depository :=
 {branchBank 10000000 with bond:={(branchBank 10000000).bond with meets149:=false}}
theorem small_issuer_bank_return :
 booksWithBonds (branchBank 10000000)=some (true,1200,7200,18812,11620,30432) ∧
 booksWithBonds (branchBank 10000001)=some (false,6000,7200,19820,11620,31440) ∧
 booksWithBonds noNotice=some (false,0,0,20072,11620,31692) := by
 refine ⟨?_,?_,?_⟩ <;>decide +kernel
end TaxLaw.BondLaw

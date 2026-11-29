import TaxLaw.InterestUnderBothActs
namespace TaxLaw.BondLaw
open Lean
def BankClaims (x : Depository) (v : BankTaxes) :=
 BothInterest x v ∧ FederalClaim x.bond ∧
 ReceiptsLaw.Gives .publicInterest (.chapter (v.bothTaxes.attributed.doingUnder23101,[x.bond.interest]))
    (.chapter (taxableCoupon x+v.interestAddedLine4)) ∧
 Gives .exemptions (.smallBank (bankBond x)) (.smallBank v.issueEligible) ∧
 Gives .exemptions (.bankCost (bankPortfolio x)) (.bankCost v.federalDenial) ∧
 Gives .adjustments (.bankCost (bankPortfolio x)) (.bankCost v.federalDenial) ∧
 Gives .expensesCorp (.excluded (false,x.depositInterestAlreadyExpensed)) (.excluded 0)
theorem interestInBoth (x : Depository) (v : BankTaxes) (h : bankReturn x=.ok v) :
 BankClaims x v := by
 have both:=interest_and_expense x v h
 obtain ⟨d,f,e,c,_⟩:=interest_and_expense x v h
 have t:x.bond.stateLocalDebt:=by simp [localBank] at d;grind
 have ca:ReceiptsLaw.chapterTwo (v.bothTaxes.attributed.doingUnder23101,[x.bond.interest])=
    some (taxableCoupon x+v.interestAddedLine4) := by
   have z:=(all_issuers _ _).mp c
   simp [ReceiptsLaw.chapterTwo] at z ⊢;grind
 refine ⟨both,for_government x.bond t,?_,?_,?_,?_,?_⟩
 · rw [ReceiptsLaw.entered];exact ReceiptsLaw.liftRule _ ca
 · rw [entered,f];rfl
 · rw [entered];exact liftRule _ e
 · rw [entered];exact liftRule _ e
 · rw [entered];rfl
end TaxLaw.BondLaw

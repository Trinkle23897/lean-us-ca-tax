import TaxLaw.MunicipalEvidence
namespace TaxLaw.BondLaw
open Lean
def InvestorClaims (x : PrivateCase) (v : HolderReturn) :=
 let b:=initialDebt x v.population v.qualifiesInClass
 InvestorFacts x v ∧ recognizes x.file v.qualifiesInClass ∧
 Gives .volume (.allowed (volumeInfo x v.population,volumeClass x)) (.allowed v.passesCap) ∧
 (fourths (volumeClass x)≠0 →
    Gives .volume (.order (issuerDebts x)) (.order v.usesFromThirdSecondFirstAndCurrent)) ∧
 Gives .common (.permission x.publicApprovals) (.permission x.conditions.issuerAndHostPublicApproval) ∧
 Gives .common (.tests (assessAll x)) (.tests v.general147) ∧
 Gives .investment (.residual (x.investment,x.activity.proceeds,false)) (.residual b.arbitrage) ∧
 Gives .reporting (.ok x.process) (.ok b.meets149) ∧
 FederalClaim b ∧ StateClaim b ∧
 FinancingLaw.Gives .prefs (.specified b) (.specified v.federalPreference) ∧
 Gives .exemptions (.expense (costAlloc (Alt.exempt103 b) x.borrowingCost)) (.expense v.us.denied) ∧
 Gives .expensesCA (.expense (costAlloc b.caOrLocalCA x.borrowingCost)) (.expense v.state.denied)
theorem qualifyingProject (x : PrivateCase) (v : HolderReturn) (h : privateIncome x=.ok v) :
 InvestorClaims x v := by
 have good:=charge_and_carry x v h
 obtain ⟨_,a,r,s,_⟩:=charge_and_carry x v h
 let b:=initialDebt x v.population v.qualifiesInClass
 have e: x.conditions.issuerAndHostPublicApproval=approved147 x.publicApprovals:=by
    simp [ready,withinRequest] at r;grind
 refine ⟨good,check_instrument _ _ a,?_,?_,?_,?_,?_,?_,for_government b rfl,no_stripping b (by simp [b,initialDebt]),?_,?_,?_⟩
 · rw [entered,congrArg HolderReturn.passesCap s];rfl
 · intro k
   rw [entered,congrArg HolderReturn.usesFromThirdSecondFirstAndCurrent s]
   simp only [finalStatement,ite_eq_right k];rfl
 · rw [entered,e];rfl
 · rw [entered,congrArg HolderReturn.general147 s];rfl
 · rw [entered];rfl
 · rw [entered];rfl
 · rw [FinancingLaw.entered,congrArg HolderReturn.federalPreference s];rfl
 · rw [entered,congrArg HolderReturn.us s]
   change _=some (Reply.expense (ledger false (Alt.exempt103 b) x.interest x.borrowingCost).denied)
   rw [(permanent_versus_deferred false _ _ _).1];rfl
 · rw [entered,congrArg HolderReturn.state s]
   change _=some (Reply.expense (ledger true b.caOrLocalCA x.interest x.borrowingCost).denied)
   rw [(permanent_versus_deferred true _ _ _).1];rfl
def FiledClaims (x : DocumentedHolder) (v : ReviewedHolder) :=
 InvestorClaims x.investor v.holder ∧
 Gives .reporting (.filing x.notice) (.filing v.missing) ∧
 (∀ i,i∈v.missing ↔ requireItem x.notice i ∧ ¬∃ d, (i,d)∈x.notice.suppliedCompletely ∧ onTime x.notice i d) ∧
 (Alt.exempt103 (initialDebt x.investor v.holder.population v.holder.qualifiesInClass) → v.missing=[])
theorem completeFiling (x : DocumentedHolder) (v : ReviewedHolder) (ok : checkedNotice x=.ok v) :
 FiledClaims x v := by
 obtain ⟨k,h,nd⟩:=conclusion_requires_filing _ _ ok
 exact ⟨qualifyingProject _ _ h,(entered _ _ _).mpr (liftRule _ k),list_each_failure _ _ k,nd⟩
end TaxLaw.BondLaw

import TaxLaw.BusinessEditions
namespace TaxLaw.CarryLaw
open Lean
open Periods
def CompanyAfterShares (x : CorporationBooks) (v : BothLosses) :=
 let t:=v.tax
 let us:=v.federalCapital
 let ca:=v.stateCapital
 CompanyPosting x v ∧
 Gives .terms (.cPeriod (carriedCapital x)) (.cPeriod (.carryYears us.loss2024 [us.year2025])) ∧
 Gives .companyBar (.cPeriod (carriedCapital x)) (.cPeriod (.carryYears ca.loss2024 [ca.year2025])) ∧
 Gives .yearsCo (.term 2023) (.term (0,20)) ∧
 Gives .currentCo (.pause (statePause x)) (.pause v.amountAndYearsPaused) ∧
 (∃ m, Gives .federal (.netOperating (corporateBasis x t)) (.netOperating m) ∧ m.claim=t.federal.canDeduct) ∧
 ca.loss2024.shortLossBack.sum=0 ∧
 (x.beforeBoth+ca.included≥1000000 → t.california.canDeduct=0) ∧
 t.corporation.federal.beforeLoss+t.corporation.california.tax=x.beforeBoth+us.included ∧
 t.corporation.netTax=t.corporation.federal.netTax+t.corporation.california.tax
theorem postedOnce (x : CorporationBooks) (v : BothLosses) (ok : firmUsingBoth x=.ok v) :
 CompanyAfterShares x v := by
 have z:=(operating_after_capital _ _).mp ok
 obtain ⟨_,q,paid⟩:=threshold_after_shares x v z
 obtain ⟨s,_,t,u,c,a⟩:=(operating_after_capital _ _).mp ok
 have loss:0<x.capital2024:=by simp [supportedCompany] at s;grind
 simp only [firmReconciles,Bool.and_eq_true,beq_iff_eq] at t
 refine ⟨z,?_,?_,?_,?_,?_,?_,fun p=>(q p).1,paid,t.2⟩
 · rw [entered,u]
   exact liftRule _ (congrArg some (each_vintage false x loss))
 · rw [entered,c]
   exact liftRule _ (congrArg some (each_vintage true x loss))
 · rw [entered];rfl
 · rw [entered,a];rfl
 · have found:=t.1.1.1.2
   cases g:deduct (corporateBasis x v.tax) with
   | none=>simp [g] at found
   | some m=>
     refine ⟨m,by rw [entered];exact liftRule _ g,?_⟩
     simpa [g] using found
 · rw [c]; exact state_bar _ _ _
end TaxLaw.CarryLaw

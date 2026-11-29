import TaxLaw.FourRentalSchedules
namespace TaxLaw.BarrierLaw
open Lean
def CompanyResult (x : MixedCompany) (v : CompanyRentalYear) :=
 let f:=federalOffice x
 let c:=x.beforeStateTaxes
 CompanyClaim x v ∧
 Gives .risk (.office f) (.office v.federal) ∧
 Gives .passive (.office f) (.office v.federal) ∧
 Gives .stateRisk (.office c) (.office v.state) ∧
 Gives .stateFirm (.office c) (.office v.state) ∧
 Gives .services (.reallocate x.service) (.reallocate ⟨false,c.service465,c.service469⟩) ∧
 v.state.heldForRisk=v.federal.heldForRisk ∧
 v.tax.caBeforeLoss-v.tax.federal.beforeLoss=(x.currentDeductibleTaxes:Int)+
     v.state.heldForPassive-v.federal.heldForPassive ∧
 (c.service469 → v.state.deduct=0) ∧ v.tax.netTax=v.tax.california.tax+v.tax.federal.netTax

theorem serviceAndActivity (x : MixedCompany) (v : CompanyRentalYear) (ok : bothOffices x=.ok v) :
 CompanyResult x v := by
 have t:=(same_firm ..).mp ok
 obtain ⟨m,u,c,_,a⟩:=(same_firm ..).mp ok
 have g:=(corporation_tiers ..).mpr u
 have h:=(corporation_tiers ..).mpr c
 have r: v.state.heldForRisk=v.federal.heldForRisk:=by
   rw [u.2.2.1,c.2.2.1];rfl
 simp only [paidSeparately,Bool.and_eq_true,beq_iff_eq] at a
 have s : serviceType false x.service=some
       ⟨false,x.beforeStateTaxes.service465,x.beforeStateTaxes.service469⟩:=by
   simp only [classifications,Bool.and_eq_true,List.all_cons] at m
   have can:=m.2.1
   cases q:serviceType false x.service with
   | none=>simp [q] at can
   | some z=>cases z; simp [q] at can;grind
 refine ⟨t,?_,?_,?_,?_,?_,r,?_,fun p=>(employee_company _ _ p h).1,by omega⟩
 · rw [entered];exact liftRule _ g
 · rw [entered];exact liftRule _ g
 · rw [entered];exact liftRule _ h
 · rw [entered];exact liftRule _ h
 · rw [entered];exact liftRule _ s
 · have x1:=u.2.1
   have x2:=c.2.1
   simp only [federalOffice] at x1;omega
end TaxLaw.BarrierLaw

import TaxLaw.HousingClaims
namespace TaxLaw.FinancingLaw
open Lean
open Issue
def localIssuer (q : Subscription) : Coupon.Issuer :=
 .government (if q.californiaOrLocal then .california else .otherState)
def localRequest (q : Subscription) : Coupon.StateQuestion :=
 ⟨localIssuer q,false,false,false,false,q.interestReceived*100,.unresolved,none⟩
theorem each_issuer (q : Subscription) :
 (ProtectedLaw.Gives .municipal (.issued (localIssuer q,debt q)) (.issued q.interestReceived) ↔ Alt.exempt103 (debt q)) ∧
 ProtectedLaw.Gives .issuer (.security (localRequest q))
    (.security (if q.californiaOrLocal then .exemptInterest else .otherBasisRequired)) := by
 constructor
 · rw [ProtectedLaw.entered]
   change (ProtectedLaw.directDebt (localIssuer q,debt q)).map ProtectedLaw.Reply.issued =
      some (.issued q.interestReceived) ↔ _
   have eqn : Coupon.municipal (localIssuer q) (debt q) = some (Alt.exempt103 (debt q)) := rfl
   have amt : (debt q).interest=q.interestReceived:=rfl
   simp [ProtectedLaw.directDebt,eqn,amt]
 · rw [ProtectedLaw.entered]
   have a : some (ProtectedLaw.stateDebt (localRequest q)) =
     some (if q.californiaOrLocal then .exemptInterest else .otherBasisRequired) := by
     apply (ProtectedLaw.local_issue _ _).mpr
     cases k:q.californiaOrLocal <;> simp [localRequest,localIssuer,Coupon.place,k]
   exact ProtectedLaw.liftRule _ a
def TenantClaims (x : RenterIssue) (v : OccupiedIssue) :=
 let q:=updatedBond x v.statusPreserved
 let b:=debt q
 Receipt142 x v ∧
 Gives .facilities (.renewal x.resident) (.renewal v.countTenant) ∧
 Gives .facilities (.elect (actualRental x)) (.elect v.metDuringInterval) ∧
 (¬v.metDuringInterval → Gives .facilities (.repair x.cure) (.repair v.statusPreserved)) ∧
 Gives .activity (.privateBonds b) (.privateBonds (kind141 b)) ∧
 (ProtectedLaw.Gives .municipal (.issued (localIssuer q,b)) (.issued q.interestReceived) ↔ v.statusPreserved) ∧
 ProtectedLaw.Gives .issuer (.security (localRequest q))
   (.security (if q.californiaOrLocal then .exemptInterest else .otherBasisRequired)) ∧
 ProtectedLaw.Gives .override (.ignored 142) (.ignored false) ∧
 Gives .prefs (.specified b) (.specified v.investor.federalPreference) ∧
 Gives .stateAlt (.ignores (0,v.investor.federalPreference,0)) (.ignores (0,0,0)) ∧
 Gives .filing (.demand (rentalOperator x,true)) (.demand v.investor.separateOperatorPenalty)
theorem changedTenant (x : RenterIssue) (v : OccupiedIssue) (ok : recordTenancy x=.ok v) :
 TenantClaims x v := by
 have t:=from_issue_to_interest x v ok
 obtain ⟨_,a,b,c,_,u,_,_,d,e,_⟩:=from_issue_to_interest x v ok
 let q:=updatedBond x v.statusPreserved
 have both:=each_issuer q
 refine ⟨t,?_,?_,?_,?_,?_,both.2,?_,?_,?_,?_⟩
 · rw [entered]; exact liftRule _ (congrArg some a)
 · rw [entered]; exact liftRule _ (congrArg some b)
 · intro h
   rw [ite_eq_right h] at c
   rw [entered]; exact liftRule _ c
 · rw [entered];rfl
 · exact both.1.trans (by rw [show Alt.exempt103 (debt q)=v.statusPreserved from u])
 · rw [ProtectedLaw.entered];rfl
 · rw [entered]; exact liftRule _ (congrArg some d.symm)
 · rw [entered];rfl
 · rw [entered]; exact liftRule _ (congrArg some e.symm)
def BuildingClaims (x : CorporationProject) (v : Sponsor) :=
 BothCredits x v ∧
 Gives .tenants (.allocation x.finance) (.allocation (v.wholeAllocationException,v.eligibleWithoutAllocation)) ∧
 Gives .corporateEarlier (.localAward (caProject x)) (.localAward v.wholeAllocationException) ∧
 Gives .corporateEarlier (.generated (givenWhole x v.wholeAllocationException)) (.generated v.taxes.requestedCA)
theorem claimedByOwner (x : CorporationProject) (v : Sponsor) (ok : companyProject x=.ok v) :
 BuildingClaims x v := by
 have t:=qualified_and_claimed x v ok
 obtain ⟨_,a,b,c,_⟩:=qualified_and_claimed x v ok
 refine ⟨t,?_,?_,?_⟩ <;> rw [entered]
 · exact liftRule _ a
 · exact liftRule _ b
 · exact liftRule _ c
end TaxLaw.FinancingLaw

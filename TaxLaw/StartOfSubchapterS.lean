import TaxLaw.MembershipByDay
namespace TaxLaw.SubSLaw
open Lean
open SmallFirm
def takesEffect (x : Filing) := (status x).toOption
def EligibleDay (x : Filing) (n : Nat) :=
 let first:=x.previousYearBegins.getD x.taxYearBegins
 x.classificationsOwnershipAndPriorReview ∧
 first.stamp≤x.filed.stamp ∧ small false x.filed x.company ∧
 (∀ h∈x.company.owners,h.allConsent) ∧
 (x.reelectPermission ∨ ∀ t,x.taxableYearsSincePreviousTermination=some t → 5≤t) ∧
 (x.taxYearBegins.stamp≤x.filed.stamp → x.earlierInYearSmallAndAllPriorConsents) ∧
 (x.filed.stamp≤n ∨ x.lateReliefApproved)
theorem effective_day (x : Filing) (last : California.Date) :
 effect x last=.thisYear ↔ EligibleDay x last.stamp := by
 cases d:x.taxableYearsSincePreviousTermination <;> simp [effect,EligibleDay,barred,d] <;>grind
def FilingRule (x : Filing) (v : Result) :=
 status x=.ok v ∧ v.ordinaryLastDayStamp=(cut x.taxYearBegins).stamp ∧
 (v.california2025SIfContinued=true ↔ EligibleDay x v.lastBusinessDayStamp)
theorem election_dates (x : Filing) (v : Result) :
 takesEffect x=some v ↔ FilingRule x v := by
 have c:(status x).toOption=some v ↔ status x=.ok v:=by cases status x <;>simp [Except.toOption]
 rw [takesEffect,c]
 constructor
 · intro h
   refine ⟨h,?_⟩
   unfold status at h
   dsimp only at h
   split at h
   · cases h
   split at h
   · cases h
   split at h
   next due _ =>
     split at h
     · cases h
     cases Except.ok.inj h
     simp only [beq_iff_eq,true_and]
     exact effective_day ..
   · cases h
 · exact And.left
deriving instance Repr,ToJson,FromJson for Revocation
/-- Dates are verified sortable dates. All shares including nonvoting
    shares count. The local duty to report by the federal deadline
    exists even when reporting late. -/
def stop (x : Revocation) : Option (Option Nat) :=
 if x.yearBegins≤x.made && x.made<x.nextBegins && x.consent≤x.shares && x.shares>0
 then some (revoke x) else none
theorem strict_majority (x : Revocation) (v : Option Nat) :
 stop x=some v ↔ x.yearBegins≤x.made ∧ x.made<x.nextBegins ∧
    x.consent≤x.shares ∧ 0<x.shares ∧
    ((v=none ∧ (2*x.consent≤x.shares ∨ x.requestedEffective.any (· < x.made))) ∨
     (x.shares<2*x.consent ∧ ¬x.requestedEffective.any (· < x.made) ∧
      v=some (x.requestedEffective.getD (if x.made≤x.lastRetroactive then x.yearBegins else x.nextBegins)))) := by
 unfold stop revoke
 cases x.requestedEffective <;>simp <;>grind

def ballots (signed : Nat) : Revocation :=
 ⟨100,signed,20250317,20250317,none,20250101,20260101⟩
end TaxLaw.SubSLaw

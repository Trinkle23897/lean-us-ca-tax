import TaxLaw.ReplacementHome
namespace TaxLaw.DamageLaw
open Lean
open Parcel California
structure DisasterParcel where
 emergencyProclaimedCounty : Bool
 countyOrdinance170 : Bool
 governorProclamationDueToThisDisaster : Bool
 realtyOrManufacturedHome : Bool
 locationWithinCounty : Bool
 ownershipAcquiredStamp : Nat
 lastDateOfDisaster : Nat
 damageEnd : Date
 homeownersOnLatestLien : Bool
 full110Before : Nat
 damageWholeParcel : Nat
 deriving Repr,ToJson,FromJson
def asEligible (s : DisasterParcel) : Damaged :=
 ⟨s.emergencyProclaimedCounty && s.countyOrdinance170 && s.governorProclamationDueToThisDisaster && s.locationWithinCounty,
 s.realtyOrManufacturedHome && s.ownershipAcquiredStamp≤s.lastDateOfDisaster,
 s.homeownersOnLatestLien,s.damageEnd,s.full110Before,s.damageWholeParcel⟩
def applicable194 (s : DisasterParcel) := (eligible194 (asEligible s),nextPay s.damageEnd)
theorem compare_percent (s : DisasterParcel) (v : Bool × Date) :
 some (applicable194 s)=some v ↔
 v.2=nextPay s.damageEnd ∧
 (v.1 ↔ s.countyOrdinance170 ∧ s.emergencyProclaimedCounty ∧ s.locationWithinCounty ∧
 s.governorProclamationDueToThisDisaster ∧ s.ownershipAcquiredStamp≤s.lastDateOfDisaster ∧
 s.realtyOrManufacturedHome ∧ s.full110Before>0 ∧
 if s.homeownersOnLatestLien then 100*s.damageWholeParcel≥min 1000000 (10*s.full110Before)
 else 100*s.damageWholeParcel≥20*s.full110Before) := by
 rcases v with ⟨a,b⟩
 have t:substantial (asEligible s) ↔
   if s.homeownersOnLatestLien then 100*s.damageWholeParcel≥min 1000000 (10*s.full110Before)
   else 100*s.damageWholeParcel≥20*s.full110Before:=by
   cases u:s.homeownersOnLatestLien <;>simp [substantial,asEligible,u] <;>omega
 rw [←t]
 simp [applicable194,eligible194,asEligible,ExclusionLaw.sameAnswer a];grind
theorem strict_next (d : Date) (ok : d.valid) :
 let t:=nextPay d
 t.stamp>d.stamp ∧ t.day=10 ∧ (t.month=4 ∨ t.month=12) ∧
 ∀ a:Date,a.day=10→ (a.month=4 ∨ a.month=12) → d.stamp<a.stamp → t.stamp≤a.stamp := by
 simp only [Date.valid] at ok
 unfold nextPay following
 simp only [Date.stamp] at *
 grind
def postponePay (s : Damaged × Deferral) := nextTerms s.1 s.2
def WhenPay (p : Damaged) (d : Deferral) (v : Next) :=
 v.ordinaryNext=nextPay p.lastDamaged ∧ v.substantialDamage=substantial p ∧
 (v.regularSecuredDeferred ↔ eligible194 p ∧ ¬d.throughImpound ∧ d.ownerTimelyClaim170OrOtherReassessment ∧
     ∃ t,d.deferralWithAssessor=some t ∧ t.stamp≤v.ordinaryNext.stamp) ∧
 (v.penaltyOnDeferredNonpaymentBadFaith ↔ d.assessorFoundNotGoodFaithAfterReassessment ∧ v.regularSecuredDeferred) ∧
 (v.noPenaltyOrInterestWhileDeferred ↔ v.regularSecuredDeferred ∧ ¬v.penaltyOnDeferredNonpaymentBadFaith) ∧
 v.nominalDue=(if v.regularSecuredDeferred then
  (dateFrom d.decision).map (fun mailed=>later v.ordinaryNext (Statute.plusDays 30 mailed)) else some v.ordinaryNext)
theorem wait_for_mail (s : Damaged × Deferral) (v : Next) :
 some (postponePay s)=some v ↔ WhenPay s.1 s.2 v := by
 rcases s with ⟨p,d⟩
 have t:deferred p d ↔ eligible194 p ∧ ¬d.throughImpound ∧ d.ownerTimelyClaim170OrOtherReassessment ∧
     ∃ a,d.deferralWithAssessor=some a ∧ a.stamp≤(nextPay p.lastDamaged).stamp := by
    cases z:d.deferralWithAssessor <;>simp [deferred,requested194,z] <;>grind
 cases v;simp only [WhenPay,postponePay,nextTerms,Option.some.injEq];grind
def beforeQuake (day : Nat) : DisasterParcel :=
 ⟨true,true,true,true,true,20250400+day,20250411,⟨2025,4,10⟩,true,92500,9250⟩
def delayed (escrow : Bool) :=
 let z:=damageAt true escrow 10
 (parcelFor z,requestFor z)
end TaxLaw.DamageLaw

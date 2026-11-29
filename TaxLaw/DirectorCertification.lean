import TaxLaw.DisasterDistricts
namespace TaxLaw.DamageLaw
open Lean
open Weather California
-- "Within 30 days and after verification" and "within 30 days
-- after verification" have different anchors. Missed deadlines
-- do not, on the wording of these provisions, erase the duty.
structure GrantClock where
 finding : Finding
 auditorCertifiedOn : Option Date
 verifiedAmountAndDate : Option (Nat × Date)
 receivedByControllerOn : Option Date
 nonworkingHolidays : List Date
 deriving Repr,FromJson,ToJson
def existing (a : Aid) (x : GrantClock) := allowed a x.finding && x.auditorCertifiedOn.isSome
def clock (wait : Bool) (x : GrantClock) :=
 (if wait then x.verifiedAmountAndDate.map Prod.snd else x.auditorCertifiedOn).map (Statute.plusDays 30)
def byTen (x : GrantClock) :=
 x.receivedByControllerOn.bind (fun d=>TraderRights.businessAfter d 10 x.nonworkingHolidays)
def lineUp (x : GrantClock) :=
 x.nonworkingHolidays.all Date.valid && x.auditorCertifiedOn.all Date.valid &&
 x.verifiedAmountAndDate.all (fun p=>p.2.valid && submittedBy p.2 x.auditorCertifiedOn) &&
 x.receivedByControllerOn.all (fun t=>t.valid && submittedBy t (x.verifiedAmountAndDate.map Prod.snd) && (byTen x).isSome)
structure GrantDue where
 actUponCountyCertification : Bool
 directorWithin : Option Date
 toCountyOnlyOnceVerified : Option Nat
 allocationBy : Option Date
 deriving Repr,ToJson,DecidableEq
def distribute (a : Aid) (wait : Bool) (x : GrantClock) : Option GrantDue :=
 if !lineUp x then none
 else if !existing a x then some ⟨false,none,none,none⟩
 else some ⟨true,clock wait x,x.verifiedAmountAndDate.map Prod.fst,byTen x⟩
theorem after_verification (a : Aid) (wait : Bool) (x : GrantClock) (v : GrantDue) :
 distribute a wait x=some v ↔ lineUp x ∧
 (v.actUponCountyCertification ↔ RegionAndYears a x.finding ∧ x.auditorCertifiedOn.isSome) ∧
 (if v.actUponCountyCertification then
    v.toCountyOnlyOnceVerified=x.verifiedAmountAndDate.map Prod.fst ∧
    v.directorWithin=clock wait x ∧ v.allocationBy=byTen x
  else v.toCountyOnlyOnceVerified=none ∧ v.directorWithin=none ∧ v.allocationBy=none) := by
 cases v; cases q:x.auditorCertifiedOn <;>simp [distribute,existing,q,←all_local_criteria] <;>grind
theorem historical_grants_only (a : Aid) (t : Standard) (x : DistrictHistory) (h : a∈grants)
 (y : x.site.fiscalStart≥2011) :
 estimated a t x=none ∧ settleAid a t x=none := by
 simp [estimated,settleAid,no_current x.site y a h]
def stampDate (n : Nat) : Date := ⟨n/10000,n/100%100,n%100⟩
def districts (a : Aid) (pos : Nat) : DistrictHistory :=
 let w:=a.eligible[pos]?.getD ⟨"",2025,[],20250101,20250101⟩
 let d:Finding:=⟨w.event,stampDate w.fromStamp,w.places.head?.getD "Los Angeles",w.fiscalStart,true⟩
 ⟨d,[⟨.other,1800,230⟩,⟨.communityCollegeDistrict,114,86⟩,
    ⟨.schoolDistrict ⟨false,false,true,true⟩,100,20⟩,⟨.countyOfficeOfEducation,350,300⟩,
    ⟨.schoolDistrict ⟨true,true,false,false⟩,700,150⟩],2250⟩
def historicClock (a : Aid) : GrantClock :=
 let c:=stampDate a.estimateBy
 ⟨(districts a 0).site,some c,some (2250,Statute.plusDays 7 c),some (Statute.plusDays 19 c),[]⟩
end TaxLaw.DamageLaw

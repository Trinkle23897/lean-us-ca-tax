import TaxLaw.TemporaryCountyAid
namespace TaxLaw.DamageLaw
open Lean
open Weather
inductive Standard where
 | verifiedHistorical | section42238 | january2013
 deriving Repr,DecidableEq
structure School where
 apportionmentUnder42238h : Bool
 under42238hAsOfJanuary2013 : Bool
 onlyBasicUnderArtIX6 : Bool
 otherwiseEstablishedBasicAid : Bool
 deriving Repr,FromJson,ToJson
inductive UnitRecipient where
 | other | countyOfficeOfEducation | communityCollegeDistrict | schoolDistrict (status : School)
 deriving Repr,FromJson,ToJson
def counted (a : Aid) (t : Standard) : UnitRecipient → Bool
 | .other=>true
 | .countyOfficeOfEducation=>false
 | .communityCollegeDistrict=> !a.collegeExclusion
 | .schoolDistrict u=>match t with
   | .verifiedHistorical=>u.otherwiseEstablishedBasicAid
   | .section42238=>u.onlyBasicUnderArtIX6 && !u.apportionmentUnder42238h
   | .january2013=>u.onlyBasicUnderArtIX6 && !u.under42238hAsOfJanuary2013
structure RevenueLoss where
 agency : UnitRecipient
 regularSecured : Nat
 supplemental : Nat
 deriving Repr,FromJson,ToJson
def sumRolls (r : RevenueLoss) := r.regularSecured+r.supplemental
structure DistrictHistory where
 site : Finding
 amounts : List RevenueLoss
 alreadyAllocated : Nat
 deriving Repr,FromJson,ToJson
def addLocal (a : Aid) (t : Standard) (rs : List RevenueLoss) :=
 ((rs.filter fun r=>counted a t r.agency).map sumRolls).sum
theorem no_county_education (a : Aid) (t : Standard) (rs : List RevenueLoss) (r : RevenueLoss)
 (k : r.agency=.countyOfficeOfEducation ∨ (∃ u,r.agency=.schoolDistrict u ∧
       (if t=.verifiedHistorical then ¬u.otherwiseEstablishedBasicAid
        else ¬u.onlyBasicUnderArtIX6 ∨ (if t=.section42238 then u.apportionmentUnder42238h else u.under42238hAsOfJanuary2013)))) :
 addLocal a t (r::rs)=addLocal a t rs := by
 have p:counted a t r.agency=false:=by
   rcases k with k|⟨u,k,h⟩
   · simp [counted,k]
   · cases t <;>simp [counted,k] at * <;>grind
 simp [addLocal,p]
def RegionAndYears (a : Aid) (x : Finding) :=
 x.triggeringDate.valid ∧ x.eligibleCountyAndProclamationAndSection170ReliefEstablished ∧
 ∃ w∈a.eligible, w.fromStamp≤x.triggeringDate.stamp ∧ x.triggeringDate.stamp≤w.toStamp ∧
   w.fiscalStart=x.fiscalStart ∧ w.event=x.eventAsSpecified ∧ (w.places=[] ∨ x.location∈w.places)
theorem all_local_criteria (a : Aid) (x : Finding) :
 allowed a x ↔ RegionAndYears a x := by
 simp [allowed,same,RegionAndYears];grind
-- Return nominal deadlines, ASAP-if-late permission, absolute
-- outer limit when specified, and sum eligible for certification.
def estimated (a : Aid) (t : Standard) (x : DistrictHistory) :=
 if allowed a x.site then some (a.estimateBy,a.asapIfAfter,a.absoluteLimit,addLocal a t x.amounts) else none
theorem county_receipts (a : Aid) (t : Standard) (x : DistrictHistory) (v : Option (Nat × Bool × Option Nat × Nat)) :
 some (estimated a t x)=some v ↔
 (RegionAndYears a x.site ∧ v=some (a.estimateBy,a.asapIfAfter,a.absoluteLimit,addLocal a t x.amounts)) ∨
 (¬RegionAndYears a x.site ∧ v=none) := by
 simp [estimated,←all_local_criteria];grind
def settleAid (a : Aid) (t : Standard) (x : DistrictHistory) :=
 let actual:=addLocal a t x.amounts
 if allowed a x.site then some (a.reconcileBy,a.asapIfRemitAfter,x.alreadyAllocated-actual,actual-x.alreadyAllocated)
 else none
theorem county_and_fund (a : Aid) (t : Standard) (x : DistrictHistory) (v : Option (Nat × Bool × Nat × Nat)) :
 some (settleAid a t x)=some v ↔
 if v.isNone then ¬RegionAndYears a x.site else
 RegionAndYears a x.site ∧ ∀ z,v=some z → z.1=a.reconcileBy ∧ z.2.1=a.asapIfRemitAfter ∧
 x.alreadyAllocated+z.2.2.2=addLocal a t x.amounts+z.2.2.1 ∧ (z.2.2.1=0 ∨ z.2.2.2=0) := by
 cases v <;>simp [settleAid,←all_local_criteria] <;>grind
end TaxLaw.DamageLaw

import TaxLaw.PersonalDisasters
import TaxLaw.LegacyDisaster
namespace TaxLaw.DamageLaw
open Lean
open California
inductive StateOr where
 | state | dc | puertoRico | virginIslands | guam | americanSamoa | northernMarianas | other
 deriving DecidableEq,Repr,FromJson,ToJson
structure StateDisaster where
 jurisdiction : StateOr
 yearBeginning : Nat
 localNaturalCatastrophe : Bool
 localFireFloodExplosionAnyCause : Bool
 governorDeterminesSeverity : Bool
 DCmayorDeterminesSeverity : Bool
 secretaryDeterminesSeverity : Bool
 deriving Repr,FromJson,ToJson
def stateOnly (x : StateDisaster) :=
 x.jurisdiction != .other && Disaster.otherStateDisaster x.yearBeginning
 (x.localNaturalCatastrophe || x.localFireFloodExplosionAnyCause)
 (if x.jurisdiction==.dc then x.DCmayorDeterminesSeverity else x.governorDeterminesSeverity)
 x.secretaryDeterminesSeverity
theorem both_officials (x : StateDisaster) (v : Bool) :
 some (stateOnly x)=some v ↔
 (v ↔ 2026≤x.yearBeginning ∧ x.jurisdiction≠.other ∧ x.secretaryDeterminesSeverity ∧
   (if x.jurisdiction=.dc then x.DCmayorDeterminesSeverity=true else x.governorDeterminesSeverity=true) ∧
    (x.localFireFloodExplosionAnyCause ∨ x.localNaturalCatastrophe)) := by
 simp [stateOnly,Disaster.otherStateDisaster,ExclusionLaw.sameAnswer v];grind
def district (yr : Nat) : StateDisaster := ⟨.dc,yr,false,true,false,true,true⟩
structure UnsafeHome where
 declarationForArea : Date
 orderOn : Date
 renderedUnsafeByThisDisasterInPresidentialArea : Bool
 localOrStateGovernmentOrderDemolishOrRelocate : Bool
 deriving Repr,FromJson,ToJson
def removal (x : UnsafeHome) :=
 if !x.declarationForArea.valid || !x.orderOn.valid then none
 else some (x.renderedUnsafeByThisDisasterInPresidentialArea && x.localOrStateGovernmentOrderDemolishOrRelocate &&
           x.orderOn.stamp≤(Statute.plusDays 120 x.declarationForArea).stamp)
theorem through_day_120 (x : UnsafeHome) (v : Bool) :
 removal x=some v ↔ x.declarationForArea.valid ∧ x.orderOn.valid ∧
 (v ↔ x.orderOn.stamp≤(Statute.plusDays 120 x.declarationForArea).stamp ∧
       x.renderedUnsafeByThisDisasterInPresidentialArea ∧ x.localOrStateGovernmentOrderDemolishOrRelocate) := by
 unfold removal
 generalize Statute.plusDays 120 x.declarationForArea=z
 simp [ExclusionLaw.sameAnswer v];grind
def homeOrdered (d : Nat) : UnsafeHome := ⟨⟨2025,1,8⟩,⟨2025,5,d⟩,true,true⟩
structure Appraisal where
 asOf : Nat
 disasterAndLossDescribed : Bool
 federalLoanOrGuarantee : Bool
 authorizedByTreasuryGuidance : Bool
 deriving Repr,FromJson,ToJson
def mayUse (x : Appraisal) :=
 Loss.usableAppraisal x.asOf x.disasterAndLossDescribed x.federalLoanOrGuarantee x.authorizedByTreasuryGuidance
theorem appraisal_evidence (x : Appraisal) (v : Bool) :
 some (mayUse x)=some v ↔ (v ↔ x.authorizedByTreasuryGuidance ∧ x.disasterAndLossDescribed ∧
 x.federalLoanOrGuarantee ∧ x.asOf≥19970805) := by
 simp [mayUse,Loss.usableAppraisal,ExclusionLaw.sameAnswer v];grind
end TaxLaw.DamageLaw

import TaxLaw.SubsidizedCategories
namespace TaxLaw.FinancingLaw
open Lean
open Issue
def kind142 (x : Project × Nat × Nat) := qualifies x.1 x.2.1 x.2.2
def ClassMet (x : Project × Nat × Nat) : Prop :=
 classTest x.1 x.2.1 ∧ x.2.2>0 ∧ x.1.qualifiedCosts≤x.2.2 ∧ 20*x.1.qualifiedCosts≥19*x.2.2
theorem purpose_at_ninety_five (x : Project × Nat × Nat) (v : Alt.Purpose) :
 some (kind142 x)=some v ↔
 (¬ClassMet x → v=.unqualified) ∧
 (ClassMet x → v=.exemptFacility (if classNumber x.1.kind=7 then 10000*x.1.qualifiedCosts/x.2.2 else 0)) := by
 simp [kind142,qualifies,ClassMet,percentAtLeast];grind

structure GovernmentLease where
 termMonths : Nat
 lifeMonths : Nat
 bindingIrrevocableNoCreditOrDepreciation : Bool
 purchaseOnlyAtFMVWhenExercised : Bool
 deriving Repr,ToJson,FromJson
def treatAsOwner (other146Waste : Bool) (x : GovernmentLease) :=
 ownedLease x.termMonths x.lifeMonths other146Waste x.bindingIrrevocableNoCreditOrDepreciation x.purchaseOnlyAtFMVWhenExercised
theorem election_term_and_option (other146Waste : Bool) (x : GovernmentLease) (v : Bool) :
 some (treatAsOwner other146Waste x)=some v ↔ (v ↔
 x.bindingIrrevocableNoCreditOrDepreciation ∧ x.purchaseOnlyAtFMVWhenExercised ∧
 (100*x.termMonths>80*x.lifeMonths → other146Waste ∧ x.termMonths≤240)) := by
 simp [treatAsOwner,ownedLease,ExclusionLaw.sameAnswer v];grind

inductive SiteUse where
 | assemblyOrRepairIncludingComponents | flightControl | launchAndReentry | loadingPeopleOrPayload
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
-- Qualification frozen to the §50902 definitions at enactment.
-- Public access is intentionally absent. US land lease includes
-- all subleases, elections and management terms.
structure Space where
 issued : Date
 atOrNearLaunchOrReentrySite : Bool
 useOfSite : SiteUse
 governmentOwnsOrLeasesFederalLand : Bool
 relevantLeasesAndAgreements : List GovernmentLease
 deriving Repr,ToJson,FromJson
def openSpace (x : Space) :=
 x.issued.valid && x.issued.stamp>20250704 && x.atOrNearLaunchOrReentrySite &&
 x.useOfSite != .other && x.governmentOwnsOrLeasesFederalLand &&
 x.relevantLeasesAndAgreements.all (treatAsOwner false)
def useSpace (x : Space) :=
 (openSpace x,openSpace x && x.useOfSite==.assemblyOrRepairIncludingComponents)
theorem post_enactment_spaceport (x : Space) (v : Bool × Bool) :
 some (useSpace x)=some v ↔
 (v.1 ↔ x.issued.valid ∧ x.issued.stamp≥20250705 ∧ x.atOrNearLaunchOrReentrySite ∧
 x.useOfSite≠.other ∧ x.governmentOwnsOrLeasesFederalLand ∧
 ∀ lease∈x.relevantLeasesAndAgreements, treatAsOwner false lease) ∧
 (v.2 ↔ v.1 ∧ x.useOfSite=.assemblyOrRepairIncludingComponents) := by
 rcases v with ⟨a,b⟩
 simp [useSpace,openSpace,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
def launchSite (day : Nat) : Space :=
 ⟨⟨2025,7,day⟩,true,.assemblyOrRepairIncludingComponents,true,[⟨240,300,true,true⟩]⟩
structure Adjunct where
 category : Nat
 office : Bool
 onPremisesDailyOperationsExceptDeMinimis : Bool
 directStorageOrTraining : Bool
 privateBusiness : Bool
 lodging : Bool
 retailTooLargeForPassengersAndEmployees : Bool
 passengerOrGeneralOutsideTerminalRetailExcludingParking : Bool
 officeForNonGovernmentNonAuthorityWorkers : Bool
 industrialOrManufacturing : Bool
 within142p1A : Bool
 deriving Repr,ToJson,FromJson
def connected (x : Adjunct) := [1,2,3,11].contains x.category
def businessExclusion (x : Adjunct) :=
 connected x && x.privateBusiness && (x.lodging || x.retailTooLargeForPassengersAndEmployees ||
 x.passengerOrGeneralOutsideTerminalRetailExcludingParking || x.officeForNonGovernmentNonAuthorityWorkers ||
 (x.industrialOrManufacturing && !x.within142p1A))
def siteEffects (x : Adjunct) :=
 let ok:=(!x.office || x.onPremisesDailyOperationsExceptDeMinimis) && !businessExclusion x
 (!ok,ok && connected x && x.directStorageOrTraining)
theorem limited_ancillary_use (x : Adjunct) (v : Bool × Bool) :
 some (siteEffects x)=some v ↔
 (v.1 ↔ businessExclusion x ∨ (x.office ∧ ¬x.onPremisesDailyOperationsExceptDeMinimis)) ∧
 (v.2 ↔ ¬v.1 ∧ x.category∈[1,2,3,11] ∧ x.directStorageOrTraining) := by
 rcases v with ⟨a,b⟩;simp [siteEffects,connected,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
end TaxLaw.FinancingLaw

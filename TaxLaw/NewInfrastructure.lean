import TaxLaw.GreenDesignation
namespace TaxLaw.FinancingLaw
open Lean
structure AccessProject where
 onlyListedBlockGroups : Bool
 residentialHouseholdsAndLackingFixedTerrestrial25down3up : List (Nat × Nat)
 deliveredOnlyToResidentialAndCommercial : Bool
 lowestMbpsDown : Nat
 lowestMbpsUp : Nat
 locationsProvided : Nat
 locationsPreviouslyWithout25down3up : Nat
 everyProviderReceivedScopeAndGigabitCapabilityRequestBeforeIssue : Bool
 leastDaysAllowedToRespondBeforeIssue : Nat
 deriving Repr,ToJson,FromJson
def underserved (q : Nat × Nat) := q.2≤q.1 && 2*q.2>q.1
def connects (x : AccessProject) :=
 let l:=x.residentialHouseholdsAndLackingFixedTerrestrial25down3up
 x.onlyListedBlockGroups && !l.isEmpty && l.all underserved &&
 x.deliveredOnlyToResidentialAndCommercial && x.lowestMbpsDown≥100 && x.lowestMbpsUp≥20 &&
 Issue.percentAtLeast 90 x.locationsPreviouslyWithout25down3up x.locationsProvided &&
 x.everyProviderReceivedScopeAndGigabitCapabilityRequestBeforeIssue && x.leastDaysAllowedToRespondBeforeIssue≥90
theorem location_and_household_tests (x : AccessProject) (v : Bool) :
 some (connects x)=some v ↔ (v ↔
 x.onlyListedBlockGroups ∧ x.residentialHouseholdsAndLackingFixedTerrestrial25down3up≠[] ∧
 (∀ h∈x.residentialHouseholdsAndLackingFixedTerrestrial25down3up, underserved h) ∧
 x.deliveredOnlyToResidentialAndCommercial ∧ x.lowestMbpsDown≥100 ∧ x.lowestMbpsUp≥20 ∧
 x.locationsPreviouslyWithout25down3up≤x.locationsProvided ∧ x.locationsProvided>0 ∧
 10*x.locationsPreviouslyWithout25down3up≥9*x.locationsProvided ∧
 x.everyProviderReceivedScopeAndGigabitCapabilityRequestBeforeIssue ∧ x.leastDaysAllowedToRespondBeforeIssue≥90) := by
 simp [connects,Issue.percentAtLeast,ExclusionLaw.sameAnswer v];grind (splits:=17)
def gap (lacking : Nat) : AccessProject := ⟨true,[(100,lacking),(100,90)],true,100,20,100,90,true,90⟩

inductive CarbonSource where
 | combustion | gasification | bioindustrial | fermentation | chemicals | fertilizers | glass | steel
 | petroleumResidues | forestProducts | agriculture | transportationLiquidFuels | other
 deriving DecidableEq,Repr,ToJson,FromJson
inductive Feed where
 | agriculturalOrPlantWaste | woodOrPaperMillByproducts | otherForestryMaintenance | commonlyRecycledPaper
 | anthracite | bituminous | subbituminous | lignite | peat | carbonizedHighBoilingResidue
 | otherRecoveredForEnergyOrFeedstock | other
 deriving DecidableEq,Repr,ToJson,FromJson
def biomass := [Feed.agriculturalOrPlantWaste,.woodOrPaperMillByproducts,.otherForestryMaintenance]
def coal := [Feed.anthracite,.bituminous,.subbituminous,.lignite,.peat]
def material (x : Feed) :=
 (biomass.contains x,coal.contains x,x==.carbonizedHighBoilingResidue,x==.otherRecoveredForEnergyOrFeedstock)
theorem materials_separately (x : Feed) (v : Bool × Bool × Bool × Bool) :
 some (material x)=some v ↔ (v.1 ↔ x∈biomass) ∧ (v.2.1 ↔ x∈coal) ∧
 (v.2.2.1 ↔ x=.carbonizedHighBoilingResidue) ∧ (v.2.2.2 ↔ x=.otherRecoveredForEnergyOrFeedstock) := by
 rcases v with ⟨a,b,c,d⟩; simp [material,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c,ExclusionLaw.sameAnswer d]
structure Emission where
 emissionsIncludingFugitive : List CarbonSource
 geologicalRawGasOrMixedProductionTreatmentTransportOrSeparation : Bool
 airSeparation : Bool
 qualifyingGasificationEquipment : Bool
 necessaryOxyFuelComponent : Bool
 deriving Repr,ToJson,FromJson
def industrial (x : Emission) :=
 x.emissionsIncludingFugitive.any (· != .other) &&
 !x.geologicalRawGasOrMixedProductionTreatmentTransportOrSeparation &&
 (!x.airSeparation || (x.qualifyingGasificationEquipment && x.necessaryOxyFuelComponent))
theorem excludes_either_defect (x : Emission) (v : Bool) :
 some (industrial x)=some v ↔ (v ↔
 (∃ s∈x.emissionsIncludingFugitive,s≠.other) ∧
 ¬x.geologicalRawGasOrMixedProductionTreatmentTransportOrSeparation ∧
 (x.airSeparation → x.qualifyingGasificationEquipment ∧ x.necessaryOxyFuelComponent)) := by
 simp [industrial,ExclusionLaw.sameAnswer v];grind
structure Capture where
 directAir45Q : Bool
 installedForSpecifiedCaptureUsesOrIntegralQualifyingSynthesisGas : Bool
 facility : Emission
 coveredSourcesAnnualDesignedGeologicalStorage : Nat
 coveredSourcesOtherwiseReleasedAnnual : Nat
 eligibleCostAccordingToGuidance : Nat
 deriving Repr,ToJson,FromJson
-- Maximum whole monetary units. When the design specifies
-- particular sources, both tonnages refer to precisely those.
def industrialComponent (x : Capture) :=
 industrial x.facility && x.installedForSpecifiedCaptureUsesOrIntegralQualifyingSynthesisGas
def allowableCapture (x : Capture) : Option Nat :=
 let n:=x.coveredSourcesAnnualDesignedGeologicalStorage
 let d:=x.coveredSourcesOtherwiseReleasedAnnual
 let cost:=x.eligibleCostAccordingToGuidance
 if x.directAir45Q then some cost
 else if !industrialComponent x then some 0
 else if d=0 || n>d then none
 else some (if 20*n≥13*d then cost else cost*n/d)
theorem cost_and_storage (x : Capture) (v : Nat) :
 allowableCapture x=some v ↔
 let n:=x.coveredSourcesAnnualDesignedGeologicalStorage
 let d:=x.coveredSourcesOtherwiseReleasedAnnual
 let cost:=x.eligibleCostAccordingToGuidance
 if x.directAir45Q then v=cost
 else if industrialComponent x then d>0 ∧ n≤d ∧
    (if 100*n≥65*d then v=cost else v=cost*n/d)
 else v=0 := by simp [allowableCapture];grind
def factory (percent : Nat) : Capture :=
 ⟨false,true,⟨[.glass],false,false,false,false⟩,percent,100,1000000⟩
end TaxLaw.FinancingLaw

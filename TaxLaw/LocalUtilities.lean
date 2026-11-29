import TaxLaw.ExemptFacility
namespace TaxLaw.FinancingLaw
open Lean
structure Power where
 issued : Date
 serviceEntirelyLocalCityAndAdjacentCountyOrTwoAdjacentCounties : Bool
 solelyOutputAcquisition : Bool
 alaskaSnettishamAcquisitionUnder1996Act : Bool
 january11997ProviderOrSuccessorSameUse : Bool
 insidePriorTerritoryOrOverlappingCityCounty : Bool
 earlierAllFacilitiesExpansionElectionBarringNewIssuance : Bool
 deriving Repr,ToJson,FromJson
def historyEnergy (x : Power) :=
 x.issued.stamp<19960820 || (x.issued.stamp>19960820 && x.alaskaSnettishamAcquisitionUnder1996Act) ||
 (x.january11997ProviderOrSuccessorSameUse && x.insidePriorTerritoryOrOverlappingCityCounty)
def powerTests (x : Power) : Option (Bool × Bool) :=
 if !x.issued.valid then none else
 some (x.solelyOutputAcquisition || x.serviceEntirelyLocalCityAndAdjacentCountyOrTwoAdjacentCounties,
      historyEnergy x && (x.issued.stamp<19960820 || !x.earlierAllFacilitiesExpansionElectionBarringNewIssuance))
theorem geography_and_successor (x : Power) (v : Bool × Bool) :
 powerTests x=some v ↔ x.issued.valid ∧
 (v.1 ↔ x.serviceEntirelyLocalCityAndAdjacentCountyOrTwoAdjacentCounties ∨ x.solelyOutputAcquisition) ∧
 (v.2 ↔ x.issued.stamp<19960820 ∨ (¬x.earlierAllFacilitiesExpansionElectionBarringNewIssuance ∧
  ((x.issued.stamp>19960820 ∧ x.alaskaSnettishamAcquisitionUnder1996Act) ∨
  (x.january11997ProviderOrSuccessorSameUse ∧ x.insidePriorTerritoryOrOverlappingCityCounty)))) := by
 rcases v with ⟨a,b⟩;simp [powerTests,historyEnergy,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
structure Transmission where
 failureSolelyFromFederalPowerOrder211Or213 : Bool
 costFinancedTaxExempt : Nat
 costAllocableLocalBeforeOrder : Nat
 issuedBeforeOrder : Bool
 sufficientTimelyEscrowOfPrincipalPremiumAndInterest : Bool
 earliestPermissibleRedemption : Bool
 expansionOfPre19960820FacilityFinancing : Bool
 compliantRelatedGroupElectionBarringNewIssues : Bool
 expansionNotFinancedThroughExemptActivityAndNotNonqualifying : Bool
 redemptionWithinSixMonthsOfLaterElectionOrFirstPermittedDay : Bool
 deriving Repr,ToJson,FromJson
def localRemedy (x : Transmission) :=
 (x.failureSolelyFromFederalPowerOrder211Or213 && x.costFinancedTaxExempt≤x.costAllocableLocalBeforeOrder,
  (x.failureSolelyFromFederalPowerOrder211Or213 && x.costFinancedTaxExempt>x.costAllocableLocalBeforeOrder &&
   x.issuedBeforeOrder && x.sufficientTimelyEscrowOfPrincipalPremiumAndInterest && x.earliestPermissibleRedemption) ||
  (x.expansionOfPre19960820FacilityFinancing && x.compliantRelatedGroupElectionBarringNewIssues &&
   x.expansionNotFinancedThroughExemptActivityAndNotNonqualifying &&
   x.redemptionWithinSixMonthsOfLaterElectionOrFirstPermittedDay))
theorem local_or_avoid_150b4 (x : Transmission) (v : Bool × Bool) :
 some (localRemedy x)=some v ↔
 (v.1 ↔ x.failureSolelyFromFederalPowerOrder211Or213 ∧ x.costFinancedTaxExempt≤x.costAllocableLocalBeforeOrder) ∧
 (v.2 ↔ (¬v.1 ∧ x.failureSolelyFromFederalPowerOrder211Or213 ∧ x.issuedBeforeOrder ∧
  x.sufficientTimelyEscrowOfPrincipalPremiumAndInterest ∧ x.earliestPermissibleRedemption) ∨
 (x.expansionOfPre19960820FacilityFinancing ∧ x.compliantRelatedGroupElectionBarringNewIssues ∧
  x.expansionNotFinancedThroughExemptActivityAndNotNonqualifying ∧
  x.redemptionWithinSixMonthsOfLaterElectionOrFirstPermittedDay)) := by
 rcases v with ⟨a,b⟩;simp [localRemedy,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
inductive Resource where
 | water (publicAvailable publicOperation ratesSetOrApprovedByListedAuthority : Bool)
 | thermal (localIncludingContiguousCounty integralNetworkHotChilledOrSteam heatingCoolingOrProcessSteam : Bool) (users : Nat)
 | hazardous (qualifiedDisposal finalPermitSubjectUnder1986Text : Bool) (financed unrelatedUsers : Nat)
 | rail (publicMSAGuidewayPassengerAndBaggageExcludingRollingStock : Bool) (maximumExpectedMphTimes1000 : Nat)
        (allPrivateOwnersIrrevocablyForegoDeductionsAndCredits : Bool) (unusedAfterThreeYears redeemedWithinSixMonths : Nat)
 | hydro (federallyLicensedGovernmentOwnedOperated wildlifeOrRequiredLicenseImprovement : Bool) (wildlifeCost net : Nat)
 deriving Repr,ToJson,FromJson
def powered : Resource → Bool
 | .water a b c => a && (b||c)
 | .thermal a b c n => a&&b&&c&&n≥2
 | .hazardous a b m n => a&&b&&m≤n
 | .rail a s b m n => a&&s>150000&&b&&m≤n
 | .hydro a b m n => a&&b&&Issue.percentAtLeast 80 m n
theorem five_resource_classes (x : Resource) (v : Bool) :
 some (powered x)=some v ↔ (v ↔ match x with
 | .water a b c => a ∧ (b ∨ c)
 | .thermal a b c n => a ∧ b ∧ c ∧ n≥2
 | .hazardous a b m n => a ∧ b ∧ m≤n
 | .rail a speed b m n => a ∧ speed>150000 ∧ b ∧ m≤n
 | .hydro a b m n => a ∧ b ∧ n>0 ∧ 5*m≥4*n ∧ m≤n) := by
 cases x <;>simp [powered,ExclusionLaw.sameAnswer v,Issue.percentAtLeast] <;> grind
end TaxLaw.FinancingLaw

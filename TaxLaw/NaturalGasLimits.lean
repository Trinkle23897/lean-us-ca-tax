import TaxLaw.SeparateMarginLimits
namespace TaxLaw.BondLaw
open Lean
structure ServiceArea where
 throughoutPriorFiveYearsNaturalGasTransmissionOrDistributionOrElectricDistribution : Bool
 contiguousCounty : Bool
 localRetailCustomers : Bool
 otherComparableUtility : Bool
 stateOrFederallyRecognized : Bool
 deriving Repr,FromJson,ToJson
def service (x : ServiceArea) :=
 x.throughoutPriorFiveYearsNaturalGasTransmissionOrDistributionOrElectricDistribution ||
 (x.contiguousCounty && x.localRetailCustomers && !x.otherComparableUtility) || x.stateOrFederallyRecognized
theorem neighboring_service (x : ServiceArea) (v : Bool) :
 some (service x)=some v ↔
 (v ↔ x.stateOrFederallyRecognized ∨
 x.throughoutPriorFiveYearsNaturalGasTransmissionOrDistributionOrElectricDistribution ∨
 (¬x.otherComparableUtility ∧ x.contiguousCounty ∧ x.localRetailCustomers)) := by
 simp [service,ExclusionLaw.sameAnswer v];grind
structure Delivery where
 customerArea : ServiceArea
 amountNotForResale : Nat
 forElectricity : Bool
 powerGeneratedByGovernmentUtility : Bool
 shareForElectricitySoldLocallyNotForResale : Nat
 deriving Repr,FromJson,ToJson
def electricity (x : Delivery) :=
 if !service x.customerArea then 0 else
 if x.forElectricity then if x.powerGeneratedByGovernmentUtility then x.shareForElectricitySoldLocallyNotForResale else 0
 else x.amountNotForResale
theorem generation_location (x : Delivery) (v : Nat) :
 some (electricity x)=some v ↔
 if ¬service x.customerArea ∨ (x.forElectricity ∧ ¬x.powerGeneratedByGovernmentUtility) then v=0
 else v=(if x.forElectricity then x.shareForElectricitySoldLocallyNotForResale else x.amountNotForResale) := by
 simp [electricity];grind
structure Supply where
 governmentUtilityResale : Bool
 sumDuringFivePriorCalendarYears : Nat
 expectedAnnualExistingDemand : Nat
 increaseSupportedByEvidenceApprovedBySecretary : Nat
 enteredBetweenTestingAndIssuanceForLocalBusinessNotResale : Bool
 previouslyUnservedOrSignificantIncrease : Bool
 incrementalContractQuantity : Nat
 transportation : Nat
 amountHeldAtIssue : Nat
 monthsInPresentPeriod : Nat
 monthsOfPrepayment : Nat
 rightsToAcquireNotAlreadyCounted : Nat
 permittedContractQuantity : Nat
 intentionalActCausedExcessOverNeedAndTransport : Bool
 deriving Repr,FromJson,ToJson
-- One annual testing period. Compare in fifths before
-- allocating inventory over the prepayment period.
def availableGas (x : Supply) :=
 let added:=if x.enteredBetweenTestingAndIssuanceForLocalBusinessNotResale && x.previouslyUnservedOrSignificantIncrease
             then x.incrementalContractQuantity else 0
 min x.sumDuringFivePriorCalendarYears (5*x.expectedAnnualExistingDemand)+
  5*(x.transportation+x.increaseSupportedByEvidenceApprovedBySecretary+added)
def supplyFits (x : Supply) :=
 x.governmentUtilityResale && !x.intentionalActCausedExcessOverNeedAndTransport &&
 x.monthsInPresentPeriod>0 && x.monthsOfPrepayment≥x.monthsInPresentPeriod &&
 5*(x.permittedContractQuantity+x.rightsToAcquireNotAlreadyCounted)*x.monthsOfPrepayment+
    5*x.amountHeldAtIssue*x.monthsInPresentPeriod ≤ availableGas x*x.monthsOfPrepayment
def supplyContract (x : List Supply) := !x.isEmpty && x.all supplyFits
theorem each_contract_year (x : List Supply) (v : Bool) :
 some (supplyContract x)=some v ↔ (v ↔ x≠[] ∧ ∀ k∈x,
 k.governmentUtilityResale ∧ ¬k.intentionalActCausedExcessOverNeedAndTransport ∧
 k.monthsOfPrepayment≥k.monthsInPresentPeriod ∧ k.monthsInPresentPeriod>0 ∧
 5*(k.permittedContractQuantity+k.rightsToAcquireNotAlreadyCounted)*k.monthsOfPrepayment+
    5*k.amountHeldAtIssue*k.monthsInPresentPeriod≤availableGas k*k.monthsOfPrepayment) := by
 simp [supplyContract,supplyFits,ExclusionLaw.sameAnswer v];grind
def importedGas (purchased : Nat) : Supply := ⟨true,1550,300,0,true,true,5,10,100,12,120,4,purchased,false⟩
end TaxLaw.BondLaw

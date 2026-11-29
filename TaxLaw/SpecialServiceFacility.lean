import TaxLaw.AdjustingRentOnSale
namespace TaxLaw.DefinitionLaw
open Lean
inductive PrimaryEnergy where
 | oil | naturalGas | coal | nuclear | alternative
 deriving Repr,DecidableEq,ToJson,FromJson
inductive Plant where
 | operatingWaste (servesResidents substantiallyAllPublicCollection : Bool)
 | electricityOrHeatToRecipient (sameSourceSequentialPowerCombinedWithUsefulEnergy : Bool) (primary : PrimaryEnergy)
 | operatingWaterTreatmentUnder212
 | operatingStorage48c6 (placedInServiceYear : Nat)
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
def specialPlant : Plant → Bool
 | .operatingWaste a b => a && b
 | .electricityOrHeatToRecipient a p => a || p==.alternative
 | .operatingWaterTreatmentUnder212 => true
 | .operatingStorage48c6 y => y>2022
 | .other => false
theorem listed_operation_or_sale (p : Plant) (v : Bool) :
 some (specialPlant p)=some v ↔ (v=true ↔ p=.operatingWaste true true ∨
  (∃ p', p=.electricityOrHeatToRecipient true p') ∨ (∃ c, p=.electricityOrHeatToRecipient c .alternative) ∨
  p=.operatingWaterTreatmentUnder212 ∨ (∃ year≥2023,p=.operatingStorage48c6 year)) := by
 rw [Option.some.injEq,Bool.eq_iff_iff]
 cases p <;> simp [specialPlant] <;>grind

/-- Any rights and incidents of the recipient or §168(h) related
    entity count, after the specific disregards in §7701(e)(4). -/
inductive Incident where
 | operates
 | aloneInspectionSovereigntyOrBreach
 | burdensOrBenefitsSolelyLawChange
 | nonperformance (significant withinProviderControl temporaryMaintenanceRepairOrImprovement financialFailure : Bool)
 | cheaperPerformance (significant onlyOutputEfficiencyOrRecovery : Bool)
 | optionOrObligationBuyAnyPortion (priceFixedDeterminable atMarket : Bool)
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
def adverse : Incident → Bool
 | .operates => true
 | .nonperformance s a b c => s && a && !b && !c
 | .cheaperPerformance a b | .optionOrObligationBuyAnyPortion a b => a && !b
 | _ => false
def forbiddenTerms : List Incident :=
 [.operates,.nonperformance true true false false,.cheaperPerformance true false,
   .optionOrObligationBuyAnyPortion true false]
theorem exceptions_to_exception (x : Incident) : adverse x=true ↔ x∈forbiddenTerms := by
 cases x <;>simp [adverse,forbiddenTerms,and_assoc]

structure LowHousing where
 property1250A1BiThroughIv : Bool
 operatedByOrFor501c3Or4 : Bool
 unitsLeasedToHouseholdsOfPrior167k : Nat
 units : Nat
 deriving Repr,ToJson,FromJson
def exemptLow (h : LowHousing) :=
 h.property1250A1BiThroughIv && h.operatedByOrFor501c3Or4 && 5*h.unitsLeasedToHouseholdsOfPrior167k≥4*h.units
/-- The factors are relevant but the statute supplies no numeric
    weights. A separate, fact-sensitive legal determination is required. -/
structure Weighed where
 recipientHasPhysicalPossession : Bool
 recipientControls : Bool
 recipientSignificantEconomicOrPossessoryInterest : Bool
 providerNoSeriousFinancialRiskFromNonperformance : Bool
 providerNoSignificantConcurrentServiceToUnrelatedPersons : Bool
 priceDoesNotSubstantiallyExceedPeriodRent : Bool
 allRelevantOrAnalogousFactorsConsidered : Bool
 properlyLease : Bool
 deriving Repr,ToJson,FromJson
end TaxLaw.DefinitionLaw

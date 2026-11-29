import TaxLaw.HousingTransfer
namespace TaxLaw.FinancingLaw
open Lean
inductive Aid where
 | projects8 | below221d3 | national236 | supplement101 | housing514_515_516_533_538 | taxCreditHousing
 | hcdLoanGrant | housing202 | bonds142d | bonds147 | community1974TitleI | cranstonTitleII | homelessIVOrV
 | cityTaxIncrement | localTrust | publicPropertyAtOrBelowMarket | localDensityOrIncentives
 | tenantVoucher | localRentControlOnly | other
 deriving DecidableEq,Repr,ToJson,FromJson
def localForms := [Aid.cityTaxIncrement,.localTrust,.publicPropertyAtOrBelowMarket,.localDensityOrIncentives]
def listed (x : Aid × Bool) :=
 ![Aid.tenantVoucher,.localRentControlOnly,.other].contains x.1 &&
 (!localForms.contains x.1 || x.2)
theorem restricted_local_assistance (x : Aid × Bool) (v : Bool) :
 some (listed x)=some v ↔ (v ↔ x.1≠.tenantVoucher ∧ x.1≠.localRentControlOnly ∧ x.1≠.other ∧
 (x.1∈localForms → x.2)) := by
 simp [listed,ExclusionLaw.sameAnswer v];grind
structure Risk where
 multifamilyRental : Bool
 mutuallyExclusiveUnitGroupsByAllAssistance : List (Nat × List Aid)
 localReceivedForBindingRentsAndTenantCeilings : Bool
 rentAndIncomeRestrictionsApartFromLocalStabilization : Bool
 lowerIncomeInitialOccupancyUnits : Nat
 nonexcludedExpiryOrInsuredPrepaymentOrSubsidyTerminationWithinFiveYearsEitherSide : Bool
 regulatoryAgreementOnAcquisition : Bool
 satisfies42eIgnoring3AiiI : Bool
 deriving Repr,ToJson,FromJson
def served (x : Risk) := (x.mutuallyExclusiveUnitGroupsByAllAssistance.map Prod.fst).sum
def aided (x : Risk) :=
 ((x.mutuallyExclusiveUnitGroupsByAllAssistance.filter fun g =>
    g.2.any fun p=>listed (p,x.localReceivedForBindingRentsAndTenantCeilings)).map Prod.fst).sum
def convertible (x : Risk) :=
 x.multifamilyRental && 0<served x && 2*aided x≥served x &&
 (!x.rentAndIncomeRestrictionsApartFromLocalStabilization ||
   (x.lowerIncomeInitialOccupancyUnits≤served x && 2*x.lowerIncomeInitialOccupancyUnits≥served x)) &&
 x.nonexcludedExpiryOrInsuredPrepaymentOrSubsidyTerminationWithinFiveYearsEitherSide &&
 x.regulatoryAgreementOnAcquisition && x.satisfies42eIgnoring3AiiI
theorem at_risk (x : Risk) (v : Bool) :
 some (convertible x)=some v ↔ (v ↔
  x.multifamilyRental ∧ 0<served x ∧ aided x≥(served x+1)/2 ∧
  (x.rentAndIncomeRestrictionsApartFromLocalStabilization →
     x.lowerIncomeInitialOccupancyUnits≤served x ∧ x.lowerIncomeInitialOccupancyUnits≥(served x+1)/2) ∧
  x.nonexcludedExpiryOrInsuredPrepaymentOrSubsidyTerminationWithinFiveYearsEitherSide ∧
  x.regulatoryAgreementOnAcquisition ∧ x.satisfies42eIgnoring3AiiI) := by
 simp [convertible,ExclusionLaw.sameAnswer v];grind
def risk (assistance : Aid) : Risk := ⟨true,[(49,[.projects8,.housing202]),(1,[assistance]),(50,[])],
 false,true,50,true,true,true⟩
structure Older where
 yearsOld : Nat
 housing514or521 : Bool
 servingVeryOrExtremelyLowIncomeWithExistingGovernmentLimit : Bool
 averageMaximumBps : Nat
 newAgreementYears : Nat
 targetedAverageBps : Nat
 ordinaryCreditsInsufficientBecauseOfLowAppraisal : Bool
 willCompleteSubstantialRehabilitation : Bool
 deriving Repr,ToJson,FromJson
def elevated (x : Older) :=
 x.yearsOld≥15 && (x.housing514or521 ||
  (x.servingVeryOrExtremelyLowIncomeWithExistingGovernmentLimit &&
   x.newAgreementYears≥55 && x.averageMaximumBps≤4500 && x.targetedAverageBps≤4500)) &&
 x.ordinaryCreditsInsufficientBecauseOfLowAppraisal && x.willCompleteSubstantialRehabilitation
-- Selection of this category excludes the additional subsidy category.
theorem oldest_allowance (x : Older) (v : Bool) :
 some (elevated x)=some v ↔ (v ↔
 x.yearsOld≥15 ∧ x.ordinaryCreditsInsufficientBecauseOfLowAppraisal ∧
 x.willCompleteSubstantialRehabilitation ∧ (¬x.housing514or521 →
  x.servingVeryOrExtremelyLowIncomeWithExistingGovernmentLimit ∧
  55≤x.newAgreementYears ∧ max x.averageMaximumBps x.targetedAverageBps≤4500)) := by
 simp [elevated,ExclusionLaw.sameAnswer v];grind
end TaxLaw.FinancingLaw

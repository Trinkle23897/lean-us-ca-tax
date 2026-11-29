import TaxLaw.PublicProjects
namespace TaxLaw.FinancingLaw
open Lean
structure RuralState where
 census2000 : Nat
 peoplePerSquareMile1000 : Nat
 growth1990Through2000PPM : Int
 nationalGrowthPPM : Int
 deriving Repr,ToJson,FromJson
def ruralState (x : RuralState) :=
 x.census2000<4500000 && x.peoplePerSquareMile1000<150000 &&
 2*x.growth1990Through2000PPM<x.nationalGrowthPPM
theorem three_strict_tests (x : RuralState) (v : Bool) :
 some (ruralState x)=some v ↔ (v ↔ x.census2000<4500000 ∧
 x.peoplePerSquareMile1000<150000 ∧ x.growth1990Through2000PPM*2<x.nationalGrowthPPM) := by
 simp [ruralState,ExclusionLaw.sameAnswer v];grind
structure Green where
 stateOr1393a5LocalNominationDays : Nat
 governmentWrittenAssurance : Bool
 proposalDemonstratesDesignAndEconomicAnalysisAndFourEnergyMeasures : Bool
 describesPVofInterestSavingsGoingToFeaturesStandardsOrBrownfield : Bool
 commercialSqFt : Nat
 leedRegisteredExpectedWithStatutoryWoodPoints : Nat
 qualifyingBrownfield : Bool
 publicResourcesIncludingNoncashAndTaxBenefits : Nat
 buildingSqFt : Nat
 acres : Nat
 rural : Bool
 permanentFTE : Nat
 constructionFTE : Nat
 professionalSportsStadiumOrArena : Bool
 deriving Repr,ToJson,FromJson
def greenCore (x : Green) :=
 Issue.percentAtLeast 75 x.leedRegisteredExpectedWithStatutoryWoodPoints x.commercialSqFt &&
 x.qualifyingBrownfield && x.publicResourcesIncludingNoncashAndTaxBenefits≥5000000 &&
 (x.buildingSqFt≥1000000 || x.acres≥20)
def mayDesignate (x : Green) :=
 greenCore x && x.stateOr1393a5LocalNominationDays≤180 && x.governmentWrittenAssurance &&
 x.proposalDemonstratesDesignAndEconomicAnalysisAndFourEnergyMeasures &&
 x.describesPVofInterestSavingsGoingToFeaturesStandardsOrBrownfield &&
 !x.professionalSportsStadiumOrArena &&
 x.permanentFTE ≥ (if x.rural then 150 else 1500) && x.constructionFTE≥(if x.rural then 100 else 1000)
theorem nomination_before_designation (x : Green) (v : Bool) :
 some (mayDesignate x)=some v ↔ (v ↔ greenCore x ∧ x.stateOr1393a5LocalNominationDays≤180 ∧
 x.governmentWrittenAssurance ∧ x.proposalDemonstratesDesignAndEconomicAnalysisAndFourEnergyMeasures ∧
 x.describesPVofInterestSavingsGoingToFeaturesStandardsOrBrownfield ∧ ¬x.professionalSportsStadiumOrArena ∧
 ((x.permanentFTE≥1500 ∧ x.constructionFTE≥1000) ∨
  (x.rural ∧ x.permanentFTE≥150 ∧ x.constructionFTE≥100))) := by
 cases h:x.rural <;>simp [mayDesignate,h,ExclusionLaw.sameAnswer v] <;>grind
structure AwardsGreen where
 secretaryAfterEPAConsultationDaysAfterApplicationClose : Nat
 individualStates : List String
 atLeastOneWithinTenMilesOf1391Zone : Bool
 atLeastOneRural : Bool
 electricityReductionKW : Nat
 dailySO2ReductionTons : Nat
 meets75PctDomesticPVExpansionComparedTo2001And2002 : Bool
 fuelCellGenerationKW : Nat
 deriving Repr,ToJson,FromJson
def nationalGreen (x : AwardsGreen) :=
 x.secretaryAfterEPAConsultationDaysAfterApplicationClose≤60 && !x.individualStates.isEmpty &&
 decide (x.individualStates.Nodup) && x.atLeastOneWithinTenMilesOf1391Zone && x.atLeastOneRural &&
 x.electricityReductionKW>150000 && x.dailySO2ReductionTons≥10 &&
 x.meets75PctDomesticPVExpansionComparedTo2001And2002 && x.fuelCellGenerationKW≥25000
theorem aggregate_designations (x : AwardsGreen) (v : Bool) :
 some (nationalGreen x)=some v ↔ (v ↔
 x.secretaryAfterEPAConsultationDaysAfterApplicationClose≤60 ∧ x.individualStates≠[] ∧
 x.individualStates.Nodup ∧ x.atLeastOneWithinTenMilesOf1391Zone ∧ x.atLeastOneRural ∧
 x.electricityReductionKW>150000 ∧ x.dailySO2ReductionTons≥10 ∧
 x.meets75PctDomesticPVExpansionComparedTo2001And2002 ∧ x.fuelCellGenerationKW≥25000) := by
 simp [nationalGreen,ExclusionLaw.sameAnswer v,and_assoc]
structure CompleteGreen where
 project : Green
 actuallyDesignatedAfterEPA : Bool
 proceedsForPrincipalOnPremisesFoodOrAlcoholSale : Nat
 daysToCertifyUseAfterCompletion : Nat
 deriving Repr,ToJson,FromJson
def certification (x : CompleteGreen) :=
 (x.actuallyDesignatedAfterEPA && greenCore x.project && x.proceedsForPrincipalOnPremisesFoodOrAlcoholSale==0,
 decide (x.daysToCertifyUseAfterCompletion≤30))
theorem no_food_and_report (x : CompleteGreen) (v : Bool × Bool) :
 some (certification x)=some v ↔ (v.1 ↔
 x.actuallyDesignatedAfterEPA ∧ greenCore x.project ∧ x.proceedsForPrincipalOnPremisesFoodOrAlcoholSale=0) ∧
 (v.2 ↔ x.daysToCertifyUseAfterCompletion≤30) := by
 rcases v with ⟨a,b⟩; simp [certification,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,and_assoc]
def ruralBuildings : Green :=
 ⟨180,true,true,true,1000000,750000,true,5000000,1000000,19,true,150,100,false⟩
end TaxLaw.FinancingLaw

import TaxLaw.BusinessCreditsRules
namespace TaxLaw.BusinessCreditsLaw
open Lean
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def employerPayrollCode : PayrollCredits → Code
  | .employerTipTax .. => .employerTipTax
  | .differentialWages .. => .differentialWages

theorem employerPayroll_every_paragraph (x : PayrollCredits) :
    coveredRows (payrollPlan x) (employerPayrollCode x).words ∧
    consequence ⟨employerPayrollCode x,some true,.employerPayroll x⟩ = .effect (.employerPayroll (decidePlan (payrollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def smallPlanCreditCode : PensionCredits → Code
  | .retirementStartup .. => .retirementStartup
  | .retirementAuto .. => .retirementAuto
  | .militaryPlan .. => .militaryPlan

theorem smallPlanCredit_every_paragraph (x : PensionCredits) :
    coveredRows (pensionPlan x) (smallPlanCreditCode x).words ∧
    consequence ⟨smallPlanCreditCode x,some true,.smallPlanCredit x⟩ = .effect (.smallPlanCredit (decidePlan (pensionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def historicalPayrollCode : HistoricalJobs → Code
  | .tribalWages .. => .tribalWages
  | .rescueTraining .. => .rescueTraining
  | .farmProtection .. => .farmProtection

theorem historicalPayroll_every_paragraph (x : HistoricalJobs) :
    coveredRows (historicalPayrollPlan x) (historicalPayrollCode x).words ∧
    consequence ⟨historicalPayrollCode x,some true,.historicalPayroll x⟩ = .effect (.historicalPayroll (decidePlan (historicalPayrollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def designatedBusinessCostsCode : SectorExpenses → Code
  | .designatedTesting .. => .designatedTesting
  | .trackAssignments .. => .trackAssignments

theorem designatedBusinessCosts_every_paragraph (x : SectorExpenses) :
    coveredRows (sectorPlan x) (designatedBusinessCostsCode x).words ∧
    consequence ⟨designatedBusinessCostsCode x,some true,.designatedBusinessCosts x⟩ = .effect (.designatedBusinessCosts (decidePlan (sectorPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def creditVintageCode : UnusedBusiness → Code
  | .businessVintage .. => .businessVintage
  | .terminalDeduction .. => .terminalDeduction

theorem creditVintage_every_paragraph (x : UnusedBusiness) :
    coveredRows (carryPlan x) (creditVintageCode x).words ∧
    consequence ⟨creditVintageCode x,some true,.creditVintage x⟩ = .effect (.creditVintage (decidePlan (carryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employerCareCode : FamilyBusiness → Code
  | .employerChildcare .. => .employerChildcare
  | .paidFamilyLeave .. => .paidFamilyLeave

theorem employerCare_every_paragraph (x : FamilyBusiness) :
    coveredRows (carePlan x) (employerCareCode x).words ∧
    consequence ⟨employerCareCode x,some true,.employerCare x⟩ = .effect (.employerCare (decidePlan (carePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def shopOrBuildingCode : ShopOrBuilding → Code
  | .healthPremium .. => .healthPremium
  | .efficientResidential .. => .efficientResidential

theorem shopOrBuilding_every_paragraph (x : ShopOrBuilding) :
    coveredRows (shopOrBuildingPlan x) (shopOrBuildingCode x).words ∧
    consequence ⟨shopOrBuildingCode x,some true,.shopOrBuilding x⟩ = .effect (.shopOrBuilding (decidePlan (shopOrBuildingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelProductionCode : DrillingAndRefining → Code
  | .enhancedOil .. => .enhancedOil
  | .marginalProduction .. => .marginalProduction
  | .lowSulfur .. => .lowSulfur

theorem fuelProduction_every_paragraph (x : DrillingAndRefining) :
    coveredRows (fuelProductionPlan x) (fuelProductionCode x).words ∧
    consequence ⟨fuelProductionCode x,some true,.fuelProduction x⟩ = .effect (.fuelProduction (decidePlan (fuelProductionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def investmentClaimsCode : InvestmentClaims → Code
  | .newMarkets .. => .newMarkets
  | .manufacturingPlant .. => .manufacturingPlant

theorem investmentClaims_every_paragraph (x : InvestmentClaims) :
    coveredRows (investmentClaimsPlan x) (investmentClaimsCode x).words ∧
    consequence ⟨investmentClaimsCode x,some true,.investmentClaims x⟩ = .effect (.investmentClaims (decidePlan (investmentClaimsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def powerClaimsCode : QualifiedPower → Code
  | .advancedNuclear .. => .advancedNuclear
  | .zeroEmissionPower .. => .zeroEmissionPower
  | .hydrogenMade .. => .hydrogenMade

theorem powerClaims_every_paragraph (x : QualifiedPower) :
    coveredRows (powerClaimsPlan x) (powerClaimsCode x).words ∧
    consequence ⟨powerClaimsCode x,some true,.powerClaims x⟩ = .effect (.powerClaims (decidePlan (powerClaimsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cleanPlantCode : CleanPlantClaims → Code
  | .electricityIssued .. => .electricityIssued
  | .electricityBasis .. => .electricityBasis

theorem cleanPlant_every_paragraph (x : CleanPlantClaims) :
    coveredRows (cleanPlantPlan x) (cleanPlantCode x).words ∧
    consequence ⟨cleanPlantCode x,some true,.cleanPlant x⟩ = .effect (.cleanPlant (decidePlan (cleanPlantPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def partClaimCode : PartClaim → Code
  | .producedAndSold .. => .producedAndSold

theorem partClaim_every_paragraph (x : PartClaim) :
    coveredRows (partClaimPlan x) (partClaimCode x).words ∧
    consequence ⟨partClaimCode x,some true,.partClaim x⟩ = .effect (.partClaim (decidePlan (partClaimPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def oxideClaimCode : OxideQuestion → Code
  | .oxideCaptured .. => .oxideCaptured

theorem oxideClaim_every_paragraph (x : OxideQuestion) :
    coveredRows (oxidePlan x) (oxideClaimCode x).words ∧
    consequence ⟨oxideClaimCode x,some true,.oxideClaim x⟩ = .effect (.oxideClaim (decidePlan (oxidePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def earnedLimitsCode : GeneralLimitQuestion → Code
  | .computedLedger .. => .computedLedger

theorem earnedLimits_every_paragraph (x : GeneralLimitQuestion) :
    coveredRows (generalLedgerPlan x) (earnedLimitsCode x).words ∧
    consequence ⟨earnedLimitsCode x,some true,.earnedLimits x⟩ = .effect (.earnedLimits (decidePlan (generalLedgerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelLotsCode : TransportCredit → Code
  | .farmerDiesel .. => .farmerDiesel
  | .transportFuel .. => .transportFuel

theorem fuelLots_every_paragraph (x : TransportCredit) :
    coveredRows (transportPlan x) (fuelLotsCode x).words ∧
    consequence ⟨fuelLotsCode x,some true,.fuelLots x⟩ = .effect (.fuelLots (decidePlan (transportPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def earlierFuelsCode : EarlierFuels → Code
  | .alcoholOrigin .. => .alcoholOrigin
  | .aircraftBlend .. => .aircraftBlend

theorem earlierFuels_every_paragraph (x : EarlierFuels) :
    coveredRows (earlierFuelPlan x) (earlierFuelsCode x).words ∧
    consequence ⟨earlierFuelsCode x,some true,.earlierFuels x⟩ = .effect (.earlierFuels (decidePlan (earlierFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def plantAwardsCode : IndustrialApplications → Code
  | .advancedCoalPlant .. => .advancedCoalPlant
  | .gasificationPlant .. => .gasificationPlant
  | .qualifiedFactory .. => .qualifiedFactory

theorem plantAwards_every_paragraph (x : IndustrialApplications) :
    coveredRows (industrialPlan x) (plantAwardsCode x).words ∧
    consequence ⟨plantAwardsCode x,some true,.plantAwards x⟩ = .effect (.plantAwards (decidePlan (industrialPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pastHouseholdCode : PriorHousehold → Code
  | .coverageMonthSet .. => .coverageMonthSet
  | .firstHomeAcquisition .. => .firstHomeAcquisition

theorem pastHousehold_every_paragraph (x : PriorHousehold) :
    coveredRows (oldHomePlan x) (pastHouseholdCode x).words ∧
    consequence ⟨pastHouseholdCode x,some true,.pastHousehold x⟩ = .effect (.pastHousehold (decidePlan (oldHomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def oldIndustryCode : NonconventionalIssue → Code
  | .fuelCoke .. => .fuelCoke

theorem oldIndustry_every_paragraph (x : NonconventionalIssue) :
    coveredRows (industrialFuelPlan x) (oldIndustryCode x).words ∧
    consequence ⟨oldIndustryCode x,some true,.oldIndustry x⟩ = .effect (.oldIndustry (decidePlan (industrialFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def priorMotorCode : AlternativeMotorIssue → Code
  | .olderCar .. => .olderCar

theorem priorMotor_every_paragraph (x : AlternativeMotorIssue) :
    coveredRows (alternativeVehiclePlan x) (priorMotorCode x).words ∧
    consequence ⟨priorMotorCode x,some true,.priorMotor x⟩ = .effect (.priorMotor (decidePlan (alternativeVehiclePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def oldProductionCode : EarlierProductionIssue → Code
  | .renewableOutput .. => .renewableOutput

theorem oldProduction_every_paragraph (x : EarlierProductionIssue) :
    coveredRows (outputVintagePlan x) (oldProductionCode x).words ∧
    consequence ⟨oldProductionCode x,some true,.oldProduction x⟩ = .effect (.oldProduction (decidePlan (outputVintagePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def priorInvestmentCode : PriorInvestmentIssue → Code
  | .energyProperty .. => .energyProperty

theorem priorInvestment_every_paragraph (x : PriorInvestmentIssue) :
    coveredRows (energyPropertyPlan x) (priorInvestmentCode x).words ∧
    consequence ⟨priorInvestmentCode x,some true,.priorInvestment x⟩ = .effect (.priorInvestment (decidePlan (energyPropertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def bottledCreditCode : SpiritsCreditIssue → Code
  | .caseCost .. => .caseCost

theorem bottledCredit_every_paragraph (x : SpiritsCreditIssue) :
    coveredRows (distilledPlan x) (bottledCreditCode x).words ∧
    consequence ⟨bottledCreditCode x,some true,.bottledCredit x⟩ = .effect (.bottledCredit (decidePlan (distilledPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def accessFirmsCode : AccessCostIssue → Code
  | .accessGroup .. => .accessGroup

theorem accessFirms_every_paragraph (x : AccessCostIssue) :
    coveredRows (accessibleFirmPlan x) (accessFirmsCode x).words ∧
    consequence ⟨accessFirmsCode x,some true,.accessFirms x⟩ = .effect (.accessFirms (decidePlan (accessibleFirmPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def priorPremiumCode : HctcProcedure → Code
  | .historicalAdvance .. => .historicalAdvance
  | .providerStatement .. => .providerStatement

theorem priorPremium_every_paragraph (x : HctcProcedure) :
    coveredRows (hctcProcedurePlan x) (priorPremiumCode x).words ∧
    consequence ⟨priorPremiumCode x,some true,.priorPremium x⟩ = .effect (.priorPremium (decidePlan (hctcProcedurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def creditedAtSourceCode : CollectionCredits → Code
  | .chapter24Amounts .. => .chapter24Amounts
  | .employeeCorrection .. => .employeeCorrection
  | .withholdingAlien .. => .withholdingAlien
  | .fuelPayments .. => .fuelPayments
  | .deemedExcess .. => .deemedExcess
  | .excessReference .. => .excessReference

theorem creditedAtSource_every_paragraph (x : CollectionCredits) :
    coveredRows (collectionCreditTerms x) (creditedAtSourceCode x).words ∧
    consequence ⟨creditedAtSourceCode x,some true,.creditedAtSource x⟩ = .effect (.creditedAtSource (decidePlan (collectionCreditTerms x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def earnedRefundsCode : EarnedRefundIssue → Code
  | .earnedHousehold .. => .earnedHousehold
  | .federalResources .. => .federalResources

theorem earnedRefunds_every_paragraph (x : EarnedRefundIssue) :
    coveredRows (earnedIncomePlan x) (earnedRefundsCode x).words ∧
    consequence ⟨earnedRefundsCode x,some true,.earnedRefunds x⟩ = .effect (.earnedRefunds (decidePlan (earnedIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def staffingClaimsCode : OpportunityIssue → Code
  | .serviceClass .. => .serviceClass
  | .commonPay .. => .commonPay
  | .qualifiedResident .. => .qualifiedResident
  | .employersOfResidents .. => .employersOfResidents

theorem staffingClaims_every_paragraph (x : OpportunityIssue) :
    coveredRows (opportunityPlan x) (staffingClaimsCode x).words ∧
    consequence ⟨staffingClaimsCode x,some true,.staffingClaims x⟩ = .effect (.staffingClaims (decidePlan (opportunityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def propertyClaimsCode : PropertyCreditIssue → Code
  | .originalInvestment .. => .originalInvestment
  | .qualifiedRestoration .. => .qualifiedRestoration
  | .leveragedProperty .. => .leveragedProperty
  | .lossOfPropertyUse .. => .lossOfPropertyUse

theorem propertyClaims_every_paragraph (x : PropertyCreditIssue) :
    coveredRows (propertyPlan x) (propertyClaimsCode x).words ∧
    consequence ⟨propertyClaimsCode x,some true,.propertyClaims x⟩ = .effect (.propertyClaims (decidePlan (propertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualMonetizationCode : MonetizationIssue → Code
  | .electivePayment .. => .electivePayment
  | .assignedCredit .. => .assignedCredit

theorem annualMonetization_every_paragraph (x : MonetizationIssue) :
    coveredRows (monetizationPlan x) (annualMonetizationCode x).words ∧
    consequence ⟨annualMonetizationCode x,some true,.annualMonetization x⟩ = .effect (.annualMonetization (decidePlan (monetizationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mixedFuelsCode : FuelExciseIssue → Code
  | .mixtureQuarter .. => .mixtureQuarter
  | .tankComponent .. => .tankComponent
  | .dyedAndRetaxed .. => .dyedAndRetaxed
  | .fuelExcessAssessment .. => .fuelExcessAssessment
  | .fuelExcessPenalty .. => .fuelExcessPenalty

theorem mixedFuels_every_paragraph (x : FuelExciseIssue) :
    coveredRows (exciseFuelsPlan x) (mixedFuelsCode x).words ∧
    consequence ⟨mixedFuelsCode x,some true,.mixedFuels x⟩ = .effect (.mixedFuels (decidePlan (exciseFuelsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundOfDutyCode : FuelRecoveryIssue → Code
  | .farmGasoline .. => .farmGasoline
  | .otherGasoline .. => .otherGasoline
  | .specialFuelUses .. => .specialFuelUses

theorem refundOfDuty_every_paragraph (x : FuelRecoveryIssue) :
    coveredRows (recoveryPlan x) (refundOfDutyCode x).words ∧
    consequence ⟨refundOfDutyCode x,some true,.refundOfDuty x⟩ = .effect (.refundOfDuty (decidePlan (recoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def researchEntriesCode : ResearchOutlays → Code
  | .foreignProject .. => .foreignProject
  | .domesticProject .. => .domesticProject
  | .expenseAdjustments .. => .expenseAdjustments

theorem researchEntries_every_paragraph (x : ResearchOutlays) :
    coveredRows (researchExpensePlan x) (researchEntriesCode x).words ∧
    consequence ⟨researchEntriesCode x,some true,.researchEntries x⟩ = .effect (.researchEntries (decidePlan (researchExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def studyLimitsCode : ResearchIssue → Code
  | .completeResearch .. => .completeResearch

theorem studyLimits_every_paragraph (x : ResearchIssue) :
    coveredRows (researchIncentivePlan x) (studyLimitsCode x).words ∧
    consequence ⟨studyLimitsCode x,some true,.studyLimits x⟩ = .effect (.studyLimits (decidePlan (researchIncentivePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def housingLimitsCode : HousingIssue → Code
  | .projectClaims .. => .projectClaims

theorem housingLimits_every_paragraph (x : HousingIssue) :
    coveredRows (housingCreditPlan x) (housingLimitsCode x).words ∧
    consequence ⟨housingLimitsCode x,some true,.housingLimits x⟩ = .effect (.housingLimits (decidePlan (housingCreditPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def personalLimitsCode : ChildLimitQuery → Code
  | .dependentsAndRefund .. => .dependentsAndRefund
  | .personalCeiling .. => .personalCeiling
  | .foreignAllowance .. => .foreignAllowance

theorem personalLimits_every_paragraph (x : ChildLimitQuery) :
    coveredRows (childLimitPlan x) (personalLimitsCode x).words ∧
    consequence ⟨personalLimitsCode x,some true,.personalLimits x⟩ = .effect (.personalLimits (decidePlan (childLimitPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def placementAwardsCode : PlacementQuery → Code
  | .adopted .. => .adopted
  | .adoptedEarlier .. => .adoptedEarlier
  | .receivedAssistance .. => .receivedAssistance

theorem placementAwards_every_paragraph (x : PlacementQuery) :
    coveredRows (placementPlan x) (placementAwardsCode x).words ∧
    consequence ⟨placementAwardsCode x,some true,.placementAwards x⟩ = .effect (.placementAwards (decidePlan (placementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def careSpendingCode : CareExpenseIssue → Code
  | .serviceCredit .. => .serviceCredit
  | .earlierService .. => .earlierService
  | .employeeAssistance .. => .employeeAssistance
  | .earlierAssistance .. => .earlierAssistance

theorem careSpending_every_paragraph (x : CareExpenseIssue) :
    coveredRows (careExpensePlan x) (careSpendingCode x).words ∧
    consequence ⟨careSpendingCode x,some true,.careSpending x⟩ = .effect (.careSpending (decidePlan (careExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def educationTermsCode : HigherLearningQuery → Code
  | .collegeStudy .. => .collegeStudy
  | .collegeBefore .. => .collegeBefore

theorem educationTerms_every_paragraph (x : HigherLearningQuery) :
    coveredRows (educationalPlan x) (educationTermsCode x).words ∧
    consequence ⟨educationTermsCode x,some true,.educationTerms x⟩ = .effect (.educationTerms (decidePlan (educationalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def educationalGiftsCode : ScholarshipGifts → Code
  | .sponsor .. => .sponsor
  | .receive .. => .receive

theorem educationalGifts_every_paragraph (x : ScholarshipGifts) :
    coveredRows (scholarshipGivingPlan x) (educationalGiftsCode x).words ∧
    consequence ⟨educationalGiftsCode x,some true,.educationalGifts x⟩ = .effect (.educationalGifts (decidePlan (scholarshipGivingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def creditsOnHomesCode : MortgageQuery → Code
  | .holder .. => .holder
  | .violations .. => .violations

theorem creditsOnHomes_every_paragraph (x : MortgageQuery) :
    coveredRows (mortgageIssuePlan x) (creditsOnHomesCode x).words ∧
    consequence ⟨creditsOnHomesCode x,some true,.creditsOnHomes x⟩ = .effect (.creditsOnHomes (decidePlan (mortgageIssuePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def payrollContributionsCode : EmploymentTaxQuestion → Code
  | .annualEmployee .. => .annualEmployee
  | .collectInEmployment .. => .collectInEmployment
  | .employerTax .. => .employerTax

theorem payrollContributions_every_paragraph (x : EmploymentTaxQuestion) :
    coveredRows (contributionPlan x) (payrollContributionsCode x).words ∧
    consequence ⟨payrollContributionsCode x,some true,.payrollContributions x⟩ = .effect (.payrollContributions (decidePlan (contributionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employerWagesCode : EmployerObligation → Code
  | .employerExemption .. => .employerExemption
  | .federalOffice .. => .federalOffice
  | .deemedFicaPayment .. => .deemedFicaPayment
  | .foreignServiceEstimate .. => .foreignServiceEstimate
  | .stateOffice .. => .stateOffice
  | .stateFicaReturn .. => .stateFicaReturn
  | .bothSectExempt .. => .bothSectExempt
  | .chapterName .. => .chapterName
  | .wageKind .. => .wageKind
  | .payable .. => .payable
  | .publicReturn .. => .publicReturn
  | .collected .. => .collected
  | .nondeductibleTax .. => .nondeductibleTax
  | .paidWrongChapter .. => .paidWrongChapter
  | .delegatedAgent .. => .delegatedAgent
  | .placement .. => .placement
  | .sales .. => .sales
  | .failureToWithhold .. => .failureToWithhold
  | .domesticService .. => .domesticService
  | .certifiedEmployer .. => .certifiedEmployer
  | .production .. => .production
  | .wageAdjustment .. => .wageAdjustment
  | .withholdingRefund .. => .withholdingRefund

theorem employerWages_every_paragraph (x : EmployerObligation) :
    coveredRows (employerPlan x) (employerWagesCode x).words ∧
    consequence ⟨employerWagesCode x,some true,.employerWages x⟩ = .effect (.employerWages (decidePlan (employerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .employerTipTax => interpretationOf library employerPayrollCode payrollPlan
      .employerPayroll .employerPayroll employerPayroll_every_paragraph (.employerTipTax (tippedWorker .foodOrBeverage))
  | .differentialWages => interpretationOf library employerPayrollCode payrollPlan
      .employerPayroll .employerPayroll employerPayroll_every_paragraph (.differentialWages (reserveDuty 3))
  | .retirementStartup => interpretationOf library smallPlanCreditCode pensionPlan
      .smallPlanCredit .smallPlanCredit smallPlanCredit_every_paragraph (.retirementStartup (startupPension 10500000))
  | .retirementAuto => interpretationOf library smallPlanCreditCode pensionPlan
      .smallPlanCredit .smallPlanCredit smallPlanCredit_every_paragraph (.retirementAuto automaticThirdYear)
  | .militaryPlan => interpretationOf library smallPlanCreditCode pensionPlan
      .smallPlanCredit .smallPlanCredit smallPlanCredit_every_paragraph (.militaryPlan (twoMilitaryPlans 3))
  | .tribalWages => interpretationOf library historicalPayrollCode historicalPayrollPlan
      .historicalPayroll .historicalPayroll historicalPayroll_every_paragraph (.tribalWages (tribalHistory 2025))
  | .rescueTraining => interpretationOf library historicalPayrollCode historicalPayrollPlan
      .historicalPayroll .historicalPayroll historicalPayroll_every_paragraph (.rescueTraining (team 2025))
  | .farmProtection => interpretationOf library historicalPayrollCode historicalPayrollPlan
      .historicalPayroll .historicalPayroll historicalPayroll_every_paragraph (.farmProtection (protectedLocation 2025))
  | .designatedTesting => interpretationOf library designatedBusinessCostsCode sectorPlan
      .designatedBusinessCosts .designatedBusinessCosts designatedBusinessCosts_every_paragraph (.designatedTesting ⟨[exampleTrial],true,true,false⟩)
  | .trackAssignments => interpretationOf library designatedBusinessCostsCode sectorPlan
      .designatedBusinessCosts .designatedBusinessCosts designatedBusinessCosts_every_paragraph (.trackAssignments (mileTransfer false))
  | .businessVintage => interpretationOf library creditVintageCode carryPlan
      .creditVintage .creditVintage creditVintage_every_paragraph (.businessVintage applicableWindow)
  | .terminalDeduction => interpretationOf library creditVintageCode carryPlan
      .creditVintage .creditVintage creditVintage_every_paragraph (.terminalDeduction (endedInvestment false))
  | .employerChildcare => interpretationOf library employerCareCode carePlan
      .employerCare .employerCare employerCare_every_paragraph (.employerChildcare (childCareWorkplace 30))
  | .paidFamilyLeave => interpretationOf library employerCareCode carePlan
      .employerCare .employerCare employerCare_every_paragraph (.paidFamilyLeave (partTimer 300))
  | .healthPremium => interpretationOf library shopOrBuildingCode shopOrBuildingPlan
      .shopOrBuilding .shopOrBuilding shopOrBuilding_every_paragraph (.healthPremium (seasonalShop 120))
  | .efficientResidential => interpretationOf library shopOrBuildingCode shopOrBuildingPlan
      .shopOrBuilding .shopOrBuilding shopOrBuilding_every_paragraph (.efficientResidential (apartments true))
  | .enhancedOil => interpretationOf library fuelProductionCode fuelProductionPlan
      .fuelProduction .fuelProduction fuelProduction_every_paragraph (.enhancedOil (treatmentPlant 2000000000000))
  | .marginalProduction => interpretationOf library fuelProductionCode fuelProductionPlan
      .fuelProduction .fuelProduction fuelProduction_every_paragraph (.marginalProduction (wetWell 9500))
  | .lowSulfur => interpretationOf library fuelProductionCode fuelProductionPlan
      .fuelProduction .fuelProduction fuelProduction_every_paragraph (.lowSulfur (dieselNotice 3))
  | .newMarkets => interpretationOf library investmentClaimsCode investmentClaimsPlan
      .investmentClaims .investmentClaims investmentClaims_every_paragraph (.newMarkets (marketIssue 1000))
  | .manufacturingPlant => interpretationOf library investmentClaimsCode investmentClaimsPlan
      .investmentClaims .investmentClaims investmentClaims_every_paragraph (.manufacturingPlant (foundry .partnership))
  | .advancedNuclear => interpretationOf library powerClaimsCode powerClaimsPlan
      .powerClaims .powerClaims powerClaims_every_paragraph (.advancedNuclear (reallocatedUnit true))
  | .zeroEmissionPower => interpretationOf library powerClaimsCode powerClaimsPlan
      .powerClaims .powerClaims powerClaims_every_paragraph (.zeroEmissionPower (reallocatedUnit false))
  | .hydrogenMade => interpretationOf library powerClaimsCode powerClaimsPlan
      .powerClaims .powerClaims powerClaims_every_paragraph (.hydrogenMade (converted 449))
  | .electricityIssued => interpretationOf library cleanPlantCode cleanPlantPlan
      .cleanPlant .cleanPlant cleanPlant_every_paragraph (.electricityIssued (cleanFacility .cleanOutput 15))
  | .electricityBasis => interpretationOf library cleanPlantCode cleanPlantPlan
      .cleanPlant .cleanPlant cleanPlant_every_paragraph (.electricityBasis (cleanFacility .cleanInvestment 15))
  | .producedAndSold => interpretationOf library partClaimCode partClaimPlan
      .partClaim .partClaim partClaim_every_paragraph (.producedAndSold (moduleLot 2))
  | .oxideCaptured => interpretationOf library oxideClaimCode oxidePlan
      .oxideClaim .oxideClaim oxideClaim_every_paragraph (.oxideCaptured (capturedCO2 5))
  | .computedLedger => interpretationOf library earnedLimitsCode generalLedgerPlan
      .earnedLimits .earnedLimits earnedLimits_every_paragraph (.computedLedger registerSample)
  | .farmerDiesel => interpretationOf library fuelLotsCode transportPlan
      .fuelLots .fuelLots fuelLots_every_paragraph (.farmerDiesel (julyAgri true true))
  | .transportFuel => interpretationOf library fuelLotsCode transportPlan
      .fuelLots .fuelLots fuelLots_every_paragraph (.transportFuel (fuelLot (-5000)))
  | .alcoholOrigin => interpretationOf library earlierFuelsCode earlierFuelPlan
      .earlierFuels .earlierFuels earlierFuels_every_paragraph (.alcoholOrigin (oldBio 2024))
  | .aircraftBlend => interpretationOf library earlierFuelsCode earlierFuelPlan
      .earlierFuels .earlierFuels earlierFuels_every_paragraph (.aircraftBlend (priorAirBlend 2024 50))
  | .advancedCoalPlant => interpretationOf library plantAwardsCode industrialPlan
      .plantAwards .plantAwards plantAwards_every_paragraph (.advancedCoalPlant (coalTest 7000))
  | .gasificationPlant => interpretationOf library plantAwardsCode industrialPlan
      .plantAwards .plantAwards plantAwards_every_paragraph (.gasificationPlant (priorGas false))
  | .qualifiedFactory => interpretationOf library plantAwardsCode industrialPlan
      .plantAwards .plantAwards plantAwards_every_paragraph (.qualifiedFactory (plantLetter 2000))
  | .coverageMonthSet => interpretationOf library pastHouseholdCode oldHomePlan
      .pastHousehold .pastHousehold pastHousehold_every_paragraph (.coverageMonthSet (tradeFamily 2021))
  | .firstHomeAcquisition => interpretationOf library pastHouseholdCode oldHomePlan
      .pastHousehold .pastHousehold pastHousehold_every_paragraph (.firstHomeAcquisition (buyer2008 2025))
  | .fuelCoke => interpretationOf library oldIndustryCode industrialFuelPlan
      .oldIndustry .oldIndustry oldIndustry_every_paragraph (.fuelCoke (cokeCredit 7))
  | .olderCar => interpretationOf library priorMotorCode alternativeVehiclePlan
      .priorMotor .priorMotor priorMotor_every_paragraph (.olderCar cellOwner)
  | .renewableOutput => interpretationOf library oldProductionCode outputVintagePlan
      .oldProduction .oldProduction oldProduction_every_paragraph (.renewableOutput renewableBill)
  | .energyProperty => interpretationOf library priorInvestmentCode energyPropertyPlan
      .priorInvestment .priorInvestment priorInvestment_every_paragraph (.energyProperty (earlySolarInvestment ⟨2024,12,31⟩))
  | .caseCost => interpretationOf library bottledCreditCode distilledPlan
      .bottledCredit .bottledCredit bottledCredit_every_paragraph (.caseCost (stateInventory false))
  | .accessGroup => interpretationOf library accessFirmsCode accessibleFirmPlan
      .accessFirms .accessFirms accessFirms_every_paragraph (.accessGroup (communityStudio 19))
  | .historicalAdvance => interpretationOf library priorPremiumCode hctcProcedurePlan
      .priorPremium .priorPremium priorPremium_every_paragraph (.historicalAdvance priorPremium)
  | .providerStatement => interpretationOf library priorPremiumCode hctcProcedurePlan
      .priorPremium .priorPremium priorPremium_every_paragraph (.providerStatement providerLedger)
  | .chapter24Amounts => interpretationOf library creditedAtSourceCode collectionCreditTerms
      .creditedAtSource .creditedAtSource creditedAtSource_every_paragraph (.chapter24Amounts wageYear2025)
  | .employeeCorrection => interpretationOf library creditedAtSourceCode collectionCreditTerms
      .creditedAtSource .creditedAtSource creditedAtSource_every_paragraph (.employeeCorrection ⟨twoPayers,0,0⟩)
  | .withholdingAlien => interpretationOf library creditedAtSourceCode collectionCreditTerms
      .creditedAtSource .creditedAtSource creditedAtSource_every_paragraph (.withholdingAlien paymentReview.foreign)
  | .fuelPayments => interpretationOf library creditedAtSourceCode collectionCreditTerms
      .creditedAtSource .creditedAtSource creditedAtSource_every_paragraph (.fuelPayments paymentReview.fuel)
  | .deemedExcess => interpretationOf library creditedAtSourceCode collectionCreditTerms
      .creditedAtSource .creditedAtSource creditedAtSource_every_paragraph (.deemedExcess paymentReview)
  | .excessReference => interpretationOf library creditedAtSourceCode collectionCreditTerms
      .creditedAtSource .creditedAtSource creditedAtSource_every_paragraph (.excessReference paymentReview)
  | .earnedHousehold => interpretationOf library earnedRefundsCode earnedIncomePlan
      .earnedRefunds .earnedRefunds earnedRefunds_every_paragraph (.earnedHousehold workingParent)
  | .federalResources => interpretationOf library earnedRefundsCode earnedIncomePlan
      .earnedRefunds .earnedRefunds earnedRefunds_every_paragraph (.federalResources (refundReview 1))
  | .serviceClass => interpretationOf library staffingClaimsCode opportunityPlan
      .staffingClaims .staffingClaims staffingClaims_every_paragraph (.serviceClass (screenedHire 399 28))
  | .commonPay => interpretationOf library staffingClaimsCode opportunityPlan
      .staffingClaims .staffingClaims staffingClaims_every_paragraph (.commonPay sharedWagesSample)
  | .qualifiedResident => interpretationOf library staffingClaimsCode opportunityPlan
      .staffingClaims .staffingClaims staffingClaims_every_paragraph (.qualifiedResident (crossingZones 28))
  | .employersOfResidents => interpretationOf library staffingClaimsCode opportunityPlan
      .staffingClaims .staffingClaims staffingClaims_every_paragraph (.employersOfResidents (affiliatedShop 5001))
  | .originalInvestment => interpretationOf library propertyClaimsCode propertyPlan
      .propertyClaims .propertyClaims propertyClaims_every_paragraph (.originalInvestment mixedInvestment)
  | .qualifiedRestoration => interpretationOf library propertyClaimsCode propertyPlan
      .propertyClaims .propertyClaims propertyClaims_every_paragraph (.qualifiedRestoration protectedBuilding)
  | .leveragedProperty => interpretationOf library propertyClaimsCode propertyPlan
      .propertyClaims .propertyClaims propertyClaims_every_paragraph (.leveragedProperty atRiskExample)
  | .lossOfPropertyUse => interpretationOf library propertyClaimsCode propertyPlan
      .propertyClaims .propertyClaims propertyClaims_every_paragraph (.lossOfPropertyUse dispositionBundle)
  | .electivePayment => interpretationOf library annualMonetizationCode monetizationPlan
      .annualMonetization .annualMonetization annualMonetization_every_paragraph (.electivePayment localGrant)
  | .assignedCredit => interpretationOf library annualMonetizationCode monetizationPlan
      .annualMonetization .annualMonetization annualMonetization_every_paragraph (.assignedCredit (annualTransfer true))
  | .mixtureQuarter => interpretationOf library mixedFuelsCode exciseFuelsPlan
      .mixedFuels .mixedFuels mixedFuels_every_paragraph (.mixtureQuarter thirdQuarterFuel)
  | .tankComponent => interpretationOf library mixedFuelsCode exciseFuelsPlan
      .mixedFuels .mixedFuels mixedFuels_every_paragraph (.tankComponent (.dyed6435 (eligibleKerosene 31)))
  | .dyedAndRetaxed => interpretationOf library mixedFuelsCode exciseFuelsPlan
      .mixedFuels .mixedFuels mixedFuels_every_paragraph (.dyedAndRetaxed (eligibleKerosene 31))
  | .fuelExcessAssessment => interpretationOf library mixedFuelsCode exciseFuelsPlan
      .mixedFuels .mixedFuels mixedFuels_every_paragraph (.fuelExcessAssessment (petroleumError 2400 1700))
  | .fuelExcessPenalty => interpretationOf library mixedFuelsCode exciseFuelsPlan
      .mixedFuels .mixedFuels mixedFuels_every_paragraph (.fuelExcessPenalty (petroleumError 1501 0))
  | .farmGasoline => interpretationOf library refundOfDutyCode recoveryPlan
      .refundOfDuty .refundOfDuty refundOfDuty_every_paragraph (.farmGasoline (ordinaryGasYear true))
  | .otherGasoline => interpretationOf library refundOfDutyCode recoveryPlan
      .refundOfDuty .refundOfDuty refundOfDuty_every_paragraph (.otherGasoline (ordinaryGasYear false))
  | .specialFuelUses => interpretationOf library refundOfDutyCode recoveryPlan
      .refundOfDuty .refundOfDuty refundOfDuty_every_paragraph (.specialFuelUses busReturn)
  | .foreignProject => interpretationOf library researchEntriesCode researchExpensePlan
      .researchEntries .researchEntries researchEntries_every_paragraph (.foreignProject (softwareOutlay .foreign))
  | .domesticProject => interpretationOf library researchEntriesCode researchExpensePlan
      .researchEntries .researchEntries researchEntries_every_paragraph (.domesticProject (softwareDeferral 60))
  | .expenseAdjustments => interpretationOf library researchEntriesCode researchExpensePlan
      .researchEntries .researchEntries researchEntries_every_paragraph (.expenseAdjustments (labAddbacks false))
  | .completeResearch => interpretationOf library studyLimitsCode researchIncentivePlan
      .studyLimits .studyLimits studyLimits_every_paragraph (.completeResearch receiveResearch)
  | .projectClaims => interpretationOf library housingLimitsCode housingCreditPlan
      .housingLimits .housingLimits housingLimits_every_paragraph (.projectClaims {property := gainedUnits 2015})
  | .dependentsAndRefund => interpretationOf library personalLimitsCode childLimitPlan
      .personalLimits .personalLimits personalLimits_every_paragraph (.dependentsAndRefund sampleChild)
  | .personalCeiling => interpretationOf library personalLimitsCode childLimitPlan
      .personalLimits .personalLimits personalLimits_every_paragraph (.personalCeiling limitWithForeign)
  | .foreignAllowance => interpretationOf library personalLimitsCode childLimitPlan
      .personalLimits .personalLimits personalLimits_every_paragraph (.foreignAllowance (smallForeignTax .single 300))
  | .adopted => interpretationOf library placementAwardsCode placementPlan
      .placementAwards .placementAwards placementAwards_every_paragraph (.adopted (tribalLedger 2025))
  | .adoptedEarlier => interpretationOf library placementAwardsCode placementPlan
      .placementAwards .placementAwards placementAwards_every_paragraph (.adoptedEarlier (tribalLedger 2024))
  | .receivedAssistance => interpretationOf library placementAwardsCode placementPlan
      .placementAwards .placementAwards placementAwards_every_paragraph (.receivedAssistance adoptingEmployee)
  | .serviceCredit => interpretationOf library careSpendingCode careExpensePlan
      .careSpending .careSpending careSpending_every_paragraph (.serviceCredit careYears)
  | .earlierService => interpretationOf library careSpendingCode careExpensePlan
      .careSpending .careSpending careSpending_every_paragraph (.earlierService careYears)
  | .employeeAssistance => interpretationOf library careSpendingCode careExpensePlan
      .careSpending .careSpending careSpending_every_paragraph (.employeeAssistance careYears)
  | .earlierAssistance => interpretationOf library careSpendingCode careExpensePlan
      .careSpending .careSpending careSpending_every_paragraph (.earlierAssistance careYears)
  | .collegeStudy => interpretationOf library educationTermsCode educationalPlan
      .educationTerms .educationTerms educationTerms_every_paragraph (.collegeStudy (collegeExample .tinByDue))
  | .collegeBefore => interpretationOf library educationTermsCode educationalPlan
      .educationTerms .educationTerms educationTerms_every_paragraph (.collegeBefore (tuitionPaidBack .tinByDue))
  | .sponsor => interpretationOf library educationalGiftsCode scholarshipGivingPlan
      .educationalGifts .educationalGifts educationalGifts_every_paragraph (.sponsor (givenToSchools 2025))
  | .receive => interpretationOf library educationalGiftsCode scholarshipGivingPlan
      .educationalGifts .educationalGifts educationalGifts_every_paragraph (.receive (givenToSchools 2025))
  | .holder => interpretationOf library creditsOnHomesCode mortgageIssuePlan
      .creditsOnHomes .creditsOnHomes creditsOnHomes_every_paragraph (.holder ⟨reissuedAfterPurchase,⟨100,200,300⟩,1250⟩)
  | .violations => interpretationOf library creditsOnHomesCode mortgageIssuePlan
      .creditsOnHomes .creditsOnHomes creditsOnHomes_every_paragraph (.violations mortgageDefaults)
  | .annualEmployee => interpretationOf library payrollContributionsCode contributionPlan
      .payrollContributions .payrollContributions payrollContributions_every_paragraph (.annualEmployee owesMedical)
  | .collectInEmployment => interpretationOf library payrollContributionsCode contributionPlan
      .payrollContributions .payrollContributions payrollContributions_every_paragraph (.collectInEmployment (tipExample 11))
  | .employerTax => interpretationOf library payrollContributionsCode contributionPlan
      .payrollContributions .payrollContributions payrollContributions_every_paragraph (.employerTax (exemptEmployer 400))
  | .employerExemption => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.employerExemption true false)
  | .federalOffice => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.federalOffice .internationalTransfer3121y)
  | .deemedFicaPayment => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.deemedFicaPayment ⟨true,true,700,⟨2025,11,20⟩⟩)
  | .foreignServiceEstimate => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.foreignServiceEstimate 2022)
  | .stateOffice => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.stateOffice .stateMedicare)
  | .stateFicaReturn => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.stateFicaReturn ⟨true,false,true⟩)
  | .bothSectExempt => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.bothSectExempt (sectExample 3))
  | .chapterName => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.chapterName 21)
  | .wageKind => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.wageKind (vestedIncome true))
  | .payable => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.payable (shortPayroll true))
  | .publicReturn => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.publicReturn ⟨true,true,false⟩)
  | .collected => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.collected true)
  | .nondeductibleTax => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.nondeductibleTax 24 660 true)
  | .paidWrongChapter => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.paidWrongChapter 22 4075 3400 true)
  | .delegatedAgent => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.delegatedAgent ⟨true,true,true,false⟩)
  | .placement => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.placement ⟨true,true,false,false,true⟩)
  | .sales => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.sales ⟨.newsDelivery,true,true,false⟩)
  | .failureToWithhold => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.failureToWithhold (Payroll.wrongClass false false))
  | .domesticService => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.domesticService (Payroll.hire 2800))
  | .certifiedEmployer => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.certifiedEmployer (DefinitionLaw.forThisEmployer 1))
  | .production => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.production (moviePayroll 1000000))
  | .wageAdjustment => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.wageAdjustment ⟨3402,2500,1000,true⟩ (some .guam))
  | .withholdingRefund => interpretationOf library employerWagesCode employerPlan
      .employerWages .employerWages employerWages_every_paragraph (.withholdingRefund 24 1500 475)

def catalog : List Code := [
  .employerTipTax, .differentialWages, .retirementStartup, .retirementAuto, .militaryPlan,
  .tribalWages, .rescueTraining, .farmProtection, .designatedTesting, .trackAssignments,
  .businessVintage, .terminalDeduction, .employerChildcare, .paidFamilyLeave, .healthPremium,
  .efficientResidential, .enhancedOil, .marginalProduction, .lowSulfur, .newMarkets,
  .manufacturingPlant, .advancedNuclear, .zeroEmissionPower, .hydrogenMade, .electricityIssued,
  .electricityBasis, .producedAndSold, .oxideCaptured, .computedLedger, .farmerDiesel,
  .transportFuel, .alcoholOrigin, .aircraftBlend, .advancedCoalPlant, .gasificationPlant,
  .qualifiedFactory, .coverageMonthSet, .firstHomeAcquisition, .fuelCoke, .olderCar,
  .renewableOutput, .energyProperty, .caseCost, .accessGroup, .historicalAdvance,
  .providerStatement, .chapter24Amounts, .employeeCorrection, .withholdingAlien, .fuelPayments,
  .deemedExcess, .excessReference, .earnedHousehold, .federalResources, .serviceClass,
  .commonPay, .qualifiedResident, .employersOfResidents, .originalInvestment, .qualifiedRestoration,
  .leveragedProperty, .lossOfPropertyUse, .electivePayment, .assignedCredit, .mixtureQuarter,
  .tankComponent, .dyedAndRetaxed, .fuelExcessAssessment, .fuelExcessPenalty, .farmGasoline,
  .otherGasoline, .specialFuelUses, .foreignProject, .domesticProject, .expenseAdjustments,
  .completeResearch, .projectClaims, .dependentsAndRefund, .personalCeiling, .foreignAllowance,
  .adopted, .adoptedEarlier, .receivedAssistance, .serviceCredit, .earlierService,
  .employeeAssistance, .earlierAssistance, .collegeStudy, .collegeBefore, .sponsor,
  .receive, .holder, .violations, .annualEmployee, .collectInEmployment,
  .employerTax, .employerExemption, .federalOffice, .deemedFicaPayment, .foreignServiceEstimate,
  .stateOffice, .stateFicaReturn, .bothSectExempt, .chapterName, .wageKind,
  .payable, .publicReturn, .collected, .nondeductibleTax, .paidWrongChapter,
  .delegatedAgent, .placement, .sales, .failureToWithhold, .domesticService,
  .certifiedEmployer, .production, .wageAdjustment, .withholdingRefund]
end TaxLaw.BusinessCreditsLaw

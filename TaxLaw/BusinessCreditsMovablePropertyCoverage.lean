import TaxLaw.BusinessCreditsMovablePropertyRules
namespace TaxLaw.BusinessCreditsMovablePropertyLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def movablePropertyCode : MovablePropertyQuestion → Code
  | .goodsRoll211 .. => .goodsRoll211
  | .goodsRoll213 .. => .goodsRoll213
  | .goodsRoll217 .. => .goodsRoll217
  | .goodsRoll224 .. => .goodsRoll224
  | .goodsRoll225 .. => .goodsRoll225
  | .goodsRoll226 .. => .goodsRoll226
  | .goodsRoll227 .. => .goodsRoll227
  | .goodsRoll228 .. => .goodsRoll228
  | .goodsRoll229 .. => .goodsRoll229
  | .goodsRoll217_1 .. => .goodsRoll217_1
  | .goodsRoll220_5 .. => .goodsRoll220_5

theorem movableProperty_every_paragraph (x : MovablePropertyQuestion) :
    coveredRows (movablePropertyPlan x) (movablePropertyCode x).words ∧
    consequence ⟨movablePropertyCode x,some true,.movableProperty x⟩ = .effect (.movableProperty (decidePlan (movablePropertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessmentCalendarCode : AssessmentCalendarQuestion → Code
  | .countyRecords162 .. => .countyRecords162
  | .countyRecords163 .. => .countyRecords163
  | .countyRecords164 .. => .countyRecords164
  | .countyRecords166 .. => .countyRecords166
  | .countyRecords167 .. => .countyRecords167
  | .countyRecords168 .. => .countyRecords168
  | .countyRecords177 .. => .countyRecords177
  | .countyRecords181 .. => .countyRecords181
  | .countyRecords185 .. => .countyRecords185
  | .countyRecords155_20 .. => .countyRecords155_20
  | .countyRecords162_1 .. => .countyRecords162_1
  | .countyRecords163_5 .. => .countyRecords163_5
  | .countyRecords168_1 .. => .countyRecords168_1

theorem assessmentCalendar_every_paragraph (x : AssessmentCalendarQuestion) :
    coveredRows (assessmentCalendarPlan x) (assessmentCalendarCode x).words ∧
    consequence ⟨assessmentCalendarCode x,some true,.assessmentCalendar x⟩ = .effect (.assessmentCalendar (decidePlan (assessmentCalendarPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def utilityAllocationCode : UtilityAllocationQuestion → Code
  | .powerUnit100 .. => .powerUnit100
  | .powerUnit100_9 .. => .powerUnit100_9
  | .powerUnit100_95 .. => .powerUnit100_95
  | .powerUnit100_96 .. => .powerUnit100_96

theorem utilityAllocation_every_paragraph (x : UtilityAllocationQuestion) :
    coveredRows (utilityAllocationPlan x) (utilityAllocationCode x).words ∧
    consequence ⟨utilityAllocationCode x,some true,.utilityAllocation x⟩ = .effect (.utilityAllocation (decidePlan (utilityAllocationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def areaDistributionCode : AreaDistributionQuestion → Code
  | .localShare100_06 .. => .localShare100_06
  | .localShare100_11 .. => .localShare100_11
  | .localShare100_6 .. => .localShare100_6
  | .localShare100_7 .. => .localShare100_7

theorem areaDistribution_every_paragraph (x : AreaDistributionQuestion) :
    coveredRows (areaDistributionPlan x) (areaDistributionCode x).words ∧
    consequence ⟨areaDistributionCode x,some true,.areaDistribution x⟩ = .effect (.areaDistribution (decidePlan (areaDistributionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def welfareAssetsCode : WelfareAssetsQuestion → Code
  | .exemptUse214_01 .. => .exemptUse214_01
  | .exemptUse214_02 .. => .exemptUse214_02
  | .exemptUse214_03 .. => .exemptUse214_03
  | .exemptUse214_05 .. => .exemptUse214_05
  | .exemptUse214_14 .. => .exemptUse214_14
  | .exemptUse214_2 .. => .exemptUse214_2
  | .exemptUse214_5 .. => .exemptUse214_5
  | .exemptUse214_6 .. => .exemptUse214_6
  | .exemptUse214_8 .. => .exemptUse214_8
  | .exemptUse214_9 .. => .exemptUse214_9

theorem welfareAssets_every_paragraph (x : WelfareAssetsQuestion) :
    coveredRows (welfareAssetsPlan x) (welfareAssetsCode x).words ∧
    consequence ⟨welfareAssetsCode x,some true,.welfareAssets x⟩ = .effect (.welfareAssets (decidePlan (welfareAssetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def developmentReliefCode : DevelopmentReliefQuestion → Code
  | .affordableSite214_06A .. => .affordableSite214_06A
  | .affordableSite214_06B .. => .affordableSite214_06B
  | .affordableSite214_07 .. => .affordableSite214_07
  | .affordableSite214_08 .. => .affordableSite214_08
  | .affordableSite214_09 .. => .affordableSite214_09
  | .affordableSite214_15 .. => .affordableSite214_15
  | .affordableSite214_15_1 .. => .affordableSite214_15_1
  | .affordableSite214_16 .. => .affordableSite214_16
  | .affordableSite214_17 .. => .affordableSite214_17
  | .affordableSite214_19 .. => .affordableSite214_19
  | .affordableSite214_18 .. => .affordableSite214_18

theorem developmentRelief_every_paragraph (x : DevelopmentReliefQuestion) :
    coveredRows (developmentReliefPlan x) (developmentReliefCode x).words ∧
    consequence ⟨developmentReliefCode x,some true,.developmentRelief x⟩ = .effect (.developmentRelief (decidePlan (developmentReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def welfareHousingCode : WelfareHousingQuestion → Code
  | .rentalWelfare214A .. => .rentalWelfare214A
  | .rentalWelfare214B .. => .rentalWelfare214B

theorem welfareHousing_every_paragraph (x : WelfareHousingQuestion) :
    coveredRows (welfareHousingPlan x) (welfareHousingCode x).words ∧
    consequence ⟨welfareHousingCode x,some true,.welfareHousing x⟩ = .effect (.welfareHousing (decidePlan (welfareHousingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def housingEvidenceCode : HousingEvidenceQuestion → Code
  | .housingClaim237 .. => .housingClaim237
  | .housingClaim259_13 .. => .housingClaim259_13
  | .housingClaim259_14 .. => .housingClaim259_14
  | .housingClaim259_15 .. => .housingClaim259_15

theorem housingEvidence_every_paragraph (x : HousingEvidenceQuestion) :
    coveredRows (housingEvidencePlan x) (housingEvidenceCode x).words ∧
    consequence ⟨housingEvidenceCode x,some true,.housingEvidence x⟩ = .effect (.housingEvidence (decidePlan (housingEvidencePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .goodsRoll211 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll211 {plant := some {plantedSeason := 2021, currentSeason := 2025, orchardFruitOrNut := true}})
  | .goodsRoll213 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll213 {exhibitImportedOnly := true, removeAfterExhibit := true, taxesElsewherePaid := true})
  | .goodsRoll217 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll217 (artLoan 10))
  | .goodsRoll224 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll224 {item := .pet})
  | .goodsRoll225 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll225 {auxiliaryOrTow := true})
  | .goodsRoll226 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll226 {sdscUcsdEquipment := true, computerEquipmentRelated := true})
  | .goodsRoll227 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll227 {vessel := some (CivicProperty.vesselCase 150 false)})
  | .goodsRoll228 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll228 (smallBoat 10000))
  | .goodsRoll229 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll229 (anchoredHome 19830101))
  | .goodsRoll217_1 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll217_1 {museum := some (CivicProperty.loan 89 false), article := some {category := .restoredAircraft}})
  | .goodsRoll220_5 => interpretationOf library movablePropertyCode movablePropertyPlan
      .movableProperty .movableProperty movableProperty_every_paragraph (.goodsRoll220_5 {antique := some ⟨true,true,true,35,5,⟨12,none,false⟩,true,true⟩})
  | .countyRecords162 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords162 (countyPetition 15))
  | .countyRecords163 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords163 {revenueFromListedLien := true, lienAtCreationCents := 120000, balanceCents := 90000})
  | .countyRecords164 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords164 (countyPetition 15))
  | .countyRecords166 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords166 (countyPetition 15))
  | .countyRecords167 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords167 (countyPetition 15))
  | .countyRecords168 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords168 (countyPetition 15))
  | .countyRecords177 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords177 {deed := some (RealEstateLaw.earlyDeed true)})
  | .countyRecords181 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords181 (claimFlood 10000))
  | .countyRecords185 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords185 (claimFlood 10000))
  | .countyRecords155_20 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords155_20 (lowCostProperty 2025 false false))
  | .countyRecords162_1 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords162_1 (countyPetition 15))
  | .countyRecords163_5 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords163_5 (countyPetition 15))
  | .countyRecords168_1 => interpretationOf library assessmentCalendarCode assessmentCalendarPlan
      .assessmentCalendar .assessmentCalendar assessmentCalendar_every_paragraph (.countyRecords168_1 (countyPetition 15))
  | .powerUnit100 => interpretationOf library utilityAllocationCode utilityAllocationPlan
      .utilityAllocation .utilityAllocation utilityAllocation_every_paragraph (.powerUnit100 (generalRateCase 1021))
  | .powerUnit100_9 => interpretationOf library utilityAllocationCode utilityAllocationPlan
      .utilityAllocation .utilityAllocation utilityAllocation_every_paragraph (.powerUnit100_9 {boeElectricGeneration := true})
  | .powerUnit100_95 => interpretationOf library utilityAllocationCode utilityAllocationPlan
      .utilityAllocation .utilityAllocation utilityAllocation_every_paragraph (.powerUnit100_95 (electricSubdivision false))
  | .powerUnit100_96 => interpretationOf library utilityAllocationCode utilityAllocationPlan
      .utilityAllocation .utilityAllocation utilityAllocation_every_paragraph (.powerUnit100_96 (electricSubdivision true))
  | .localShare100_06 => interpretationOf library areaDistributionCode areaDistributionPlan
      .areaDistribution .areaDistribution areaDistribution_every_paragraph (.localShare100_06 (countyBorrowing 40000))
  | .localShare100_11 => interpretationOf library areaDistributionCode areaDistributionPlan
      .areaDistribution .areaDistribution areaDistribution_every_paragraph (.localShare100_11 (railTerminal 100000000))
  | .localShare100_6 => interpretationOf library areaDistributionCode areaDistributionPlan
      .areaDistribution .areaDistribution areaDistribution_every_paragraph (.localShare100_6 {river := some ⟨true,1991,1000,1000,1200,40,20,1000,50,70⟩})
  | .localShare100_7 => interpretationOf library areaDistributionCode areaDistributionPlan
      .areaDistribution .areaDistribution areaDistribution_every_paragraph (.localShare100_7 (victorValley 2023))
  | .exemptUse214_01 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_01 (reserveBoundary 29999))
  | .exemptUse214_02 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_02 (reserveBoundary 29999))
  | .exemptUse214_03 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_03 (tribalReserve 2026))
  | .exemptUse214_05 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_05 {mixed := some (WelfareLand.occupiedPart 7501)})
  | .exemptUse214_14 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_14 {entity := some nonprofitCenter, annualRummageStorageGivingNetToCityCountyMuseum := true})
  | .exemptUse214_2 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_2 {construction := some ⟨true,false,true,false,true,true⟩})
  | .exemptUse214_5 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_5 {entity := some nonprofitCenter, mixedOrBelowCollegeOnlyEligibleSchool := true})
  | .exemptUse214_6 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_6 {entity := some nonprofitCenter, lease := some ⟨85000,85000,false,true,true,true,true,false,true,false⟩})
  | .exemptUse214_8 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_8 {clearance := some {organization501c3Or23701d := true, validFiledCertificate := true}})
  | .exemptUse214_9 => interpretationOf library welfareAssetsCode welfareAssetsPlan
      .welfareAssets .welfareAssets welfareAssets_every_paragraph (.exemptUse214_9 (clinicCare 100))
  | .affordableSite214_06A => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_06A (pilotHistory 2015))
  | .affordableSite214_06B => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_06B (pilotHistory 2015))
  | .affordableSite214_07 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_07 (pilotHistory 2014))
  | .affordableSite214_08 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_08 (pilotHistory 2014))
  | .affordableSite214_09 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_09 (pilotHistory 2015))
  | .affordableSite214_15 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_15 {buildingForBuyers with salePlan := some {buildingOrRehabilitationPrimary := true, atCostToLowIncome := true, interestFree := true, nondiscriminatory := true}})
  | .affordableSite214_15_1 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_15_1 buildingForBuyers)
  | .affordableSite214_16 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_16 (excessCase 2005))
  | .affordableSite214_17 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_17 (excessCase 2016))
  | .affordableSite214_19 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_19 (excessCase 2017))
  | .affordableSite214_18 => interpretationOf library developmentReliefCode developmentReliefPlan
      .developmentRelief .developmentRelief developmentRelief_every_paragraph (.affordableSite214_18 (communityDevelopment 2031 2036))
  | .rentalWelfare214A => interpretationOf library welfareHousingCode welfareHousingPlan
      .welfareHousing .welfareHousing welfareHousing_every_paragraph (.rentalWelfare214A residentialMeritExample)
  | .rentalWelfare214B => interpretationOf library welfareHousingCode welfareHousingPlan
      .welfareHousing .welfareHousing welfareHousing_every_paragraph (.rentalWelfare214B (moderateRentBuilding 1800))
  | .housingClaim237 => interpretationOf library housingEvidenceCode housingEvidencePlan
      .housingEvidence .housingEvidence housingEvidence_every_paragraph (.housingClaim237 tribalLessor)
  | .housingClaim259_13 => interpretationOf library housingEvidenceCode housingEvidencePlan
      .housingEvidence .housingEvidence housingEvidence_every_paragraph (.housingClaim259_13 tribalLessor)
  | .housingClaim259_14 => interpretationOf library housingEvidenceCode housingEvidencePlan
      .housingEvidence .housingEvidence housingEvidence_every_paragraph (.housingClaim259_14 evidenceOfPrivateHousing)
  | .housingClaim259_15 => interpretationOf library housingEvidenceCode housingEvidencePlan
      .housingEvidence .housingEvidence housingEvidence_every_paragraph (.housingClaim259_15 (increasedTenantEvidence true))

def catalog : List Code := [
  .goodsRoll211, .goodsRoll213, .goodsRoll217, .goodsRoll224, .goodsRoll225,
  .goodsRoll226, .goodsRoll227, .goodsRoll228, .goodsRoll229, .goodsRoll217_1,
  .goodsRoll220_5, .countyRecords162, .countyRecords163, .countyRecords164, .countyRecords166,
  .countyRecords167, .countyRecords168, .countyRecords177, .countyRecords181, .countyRecords185,
  .countyRecords155_20, .countyRecords162_1, .countyRecords163_5, .countyRecords168_1, .powerUnit100,
  .powerUnit100_9, .powerUnit100_95, .powerUnit100_96, .localShare100_06, .localShare100_11,
  .localShare100_6, .localShare100_7, .exemptUse214_01, .exemptUse214_02, .exemptUse214_03,
  .exemptUse214_05, .exemptUse214_14, .exemptUse214_2, .exemptUse214_5, .exemptUse214_6,
  .exemptUse214_8, .exemptUse214_9, .affordableSite214_06A, .affordableSite214_06B, .affordableSite214_07,
  .affordableSite214_08, .affordableSite214_09, .affordableSite214_15, .affordableSite214_15_1, .affordableSite214_16,
  .affordableSite214_17, .affordableSite214_19, .affordableSite214_18, .rentalWelfare214A, .rentalWelfare214B,
  .housingClaim237, .housingClaim259_13, .housingClaim259_14, .housingClaim259_15]
end TaxLaw.BusinessCreditsMovablePropertyLaw

import TaxLaw.CorporateEarningsManagingSupplementTaxesRules
namespace TaxLaw.CorporateEarningsManagingSupplementTaxesLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def managingSupplementTaxesCode : SupplementCollectionAndShareQuery → Code
  | .tax75z51 .. => .tax75z51
  | .tax75z52 .. => .tax75z52
  | .tax75z54 .. => .tax75z54
  | .tax75z55 .. => .tax75z55
  | .tax75z60 .. => .tax75z60
  | .tax75z65 .. => .tax75z65
  | .tax75z70 .. => .tax75z70

theorem managingSupplementTaxes_every_paragraph (x : SupplementCollectionAndShareQuery) :
    coveredRows (managingSupplementTaxesPlan x) (managingSupplementTaxesCode x).words ∧
    consequence ⟨managingSupplementTaxesCode x,some true,.managingSupplementTaxes x⟩ = .effect (.managingSupplementTaxes (decidePlan (managingSupplementTaxesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyGrowthAndReceiptsCode : AllocatingCountyRevenueQuery → Code
  | .tax95 .. => .tax95
  | .tax95z2 .. => .tax95z2
  | .tax95z3 .. => .tax95z3
  | .tax96 .. => .tax96
  | .tax96z1 .. => .tax96z1
  | .tax96z2 .. => .tax96z2
  | .tax96z5 .. => .tax96z5

theorem agencyGrowthAndReceipts_every_paragraph (x : AllocatingCountyRevenueQuery) :
    coveredRows (agencyGrowthAndReceiptsPlan x) (agencyGrowthAndReceiptsCode x).words ∧
    consequence ⟨agencyGrowthAndReceiptsCode x,some true,.agencyGrowthAndReceipts x⟩ = .effect (.agencyGrowthAndReceipts (decidePlan (agencyGrowthAndReceiptsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def shiftedDistrictRevenueCode : LocalAuthorityExceptionQuery → Code
  | .tax96z11 .. => .tax96z11
  | .tax96z15 .. => .tax96z15
  | .tax96z16 .. => .tax96z16
  | .tax96z165 .. => .tax96z165
  | .tax96z18 .. => .tax96z18
  | .tax96z21 .. => .tax96z21
  | .tax96z22 .. => .tax96z22
  | .tax96z23 .. => .tax96z23
  | .tax96z3 .. => .tax96z3
  | .tax96z31 .. => .tax96z31
  | .tax96z4 .. => .tax96z4
  | .tax96z6 .. => .tax96z6
  | .tax96z8 .. => .tax96z8

theorem shiftedDistrictRevenue_every_paragraph (x : LocalAuthorityExceptionQuery) :
    coveredRows (shiftedDistrictRevenuePlan x) (shiftedDistrictRevenueCode x).words ∧
    consequence ⟨shiftedDistrictRevenueCode x,some true,.shiftedDistrictRevenue x⟩ = .effect (.shiftedDistrictRevenue (decidePlan (shiftedDistrictRevenuePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def adminAssessorFinancingCode : CountyBindingAwardsQuery → Code
  | .tax95z31 .. => .tax95z31
  | .tax95z35 .. => .tax95z35
  | .tax95z60 .. => .tax95z60

theorem adminAssessorFinancing_every_paragraph (x : CountyBindingAwardsQuery) :
    coveredRows (adminAssessorFinancingPlan x) (adminAssessorFinancingCode x).words ∧
    consequence ⟨adminAssessorFinancingCode x,some true,.adminAssessorFinancing x⟩ = .effect (.adminAssessorFinancing (decidePlan (adminAssessorFinancingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateCountyAssessorSupportCode : LocalValuationStaffQuery → Code
  | .tax95z5 .. => .tax95z5
  | .tax95z50 .. => .tax95z50

theorem stateCountyAssessorSupport_every_paragraph (x : LocalValuationStaffQuery) :
    coveredRows (stateCountyAssessorSupportPlan x) (stateCountyAssessorSupportCode x).words ∧
    consequence ⟨stateCountyAssessorSupportCode x,some true,.stateCountyAssessorSupport x⟩ = .effect (.stateCountyAssessorSupport (decidePlan (stateCountyAssessorSupportPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def schoolInitialEraShiftCode : EducationShiftAndRestorationQuery → Code
  | .tax97 .. => .tax97
  | .tax97z1 .. => .tax97z1
  | .tax97z2 .. => .tax97z2
  | .tax97z21 .. => .tax97z21
  | .tax97z23 .. => .tax97z23

theorem schoolInitialEraShift_every_paragraph (x : EducationShiftAndRestorationQuery) :
    coveredRows (schoolInitialEraShiftPlan x) (schoolInitialEraShiftCode x).words ∧
    consequence ⟨schoolInitialEraShiftCode x,some true,.schoolInitialEraShift x⟩ = .effect (.schoolInitialEraShift (decidePlan (schoolInitialEraShiftPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyAndEducationOffsetsCode : LocalEducationExceptionsQuery → Code
  | .tax97z3 .. => .tax97z3
  | .tax97z31 .. => .tax97z31
  | .tax97z313 .. => .tax97z313
  | .tax97z33 .. => .tax97z33
  | .tax97z34 .. => .tax97z34
  | .tax97z36 .. => .tax97z36
  | .tax97z37 .. => .tax97z37
  | .tax97z39 .. => .tax97z39
  | .tax97z4 .. => .tax97z4
  | .tax97z41 .. => .tax97z41
  | .tax97z44 .. => .tax97z44
  | .tax97z45 .. => .tax97z45
  | .tax97z46 .. => .tax97z46

theorem agencyAndEducationOffsets_every_paragraph (x : LocalEducationExceptionsQuery) :
    coveredRows (agencyAndEducationOffsetsPlan x) (agencyAndEducationOffsetsCode x).words ∧
    consequence ⟨agencyAndEducationOffsetsCode x,some true,.agencyAndEducationOffsets x⟩ = .effect (.agencyAndEducationOffsets (decidePlan (agencyAndEducationOffsetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exchangesSalesVehicleCode : PropertyInLieuRevenueQuery → Code
  | .tax97z68 .. => .tax97z68
  | .tax97z69 .. => .tax97z69
  | .tax97z70 .. => .tax97z70

theorem exchangesSalesVehicle_every_paragraph (x : PropertyInLieuRevenueQuery) :
    coveredRows (exchangesSalesVehiclePlan x) (exchangesSalesVehicleCode x).words ∧
    consequence ⟨exchangesSalesVehicleCode x,some true,.exchangesSalesVehicle x⟩ = .effect (.exchangesSalesVehicle (decidePlan (exchangesSalesVehiclePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def alternativeLocalCutsCode : DistrictShiftIntoEducationQuery → Code
  | .tax97z71 .. => .tax97z71
  | .tax97z72 .. => .tax97z72
  | .tax97z73 .. => .tax97z73
  | .tax97z76 .. => .tax97z76
  | .tax97z78 .. => .tax97z78
  | .tax97z81 .. => .tax97z81

theorem alternativeLocalCuts_every_paragraph (x : DistrictShiftIntoEducationQuery) :
    coveredRows (alternativeLocalCutsPlan x) (alternativeLocalCutsCode x).words ∧
    consequence ⟨alternativeLocalCutsCode x,some true,.alternativeLocalCuts x⟩ = .effect (.alternativeLocalCuts (decidePlan (alternativeLocalCutsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyEquityShareCode : MunicipalTaxEquityQuery → Code
  | .tax98 .. => .tax98
  | .tax98z01 .. => .tax98z01
  | .tax98z02 .. => .tax98z02
  | .tax98z1 .. => .tax98z1

theorem agencyEquityShare_every_paragraph (x : MunicipalTaxEquityQuery) :
    coveredRows (agencyEquitySharePlan x) (agencyEquityShareCode x).words ∧
    consequence ⟨agencyEquityShareCode x,some true,.agencyEquityShare x⟩ = .effect (.agencyEquityShare (decidePlan (agencyEquitySharePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def areaResolutionExchangeCode : TaxBoundaryExchangeQuery → Code
  | .tax99 .. => .tax99
  | .tax99z01 .. => .tax99z01
  | .tax99z02 .. => .tax99z02
  | .tax99z03 .. => .tax99z03
  | .tax99z1 .. => .tax99z1
  | .tax99z3 .. => .tax99z3

theorem areaResolutionExchange_every_paragraph (x : TaxBoundaryExchangeQuery) :
    coveredRows (areaResolutionExchangePlan x) (areaResolutionExchangeCode x).words ∧
    consequence ⟨areaResolutionExchangeCode x,some true,.areaResolutionExchange x⟩ = .effect (.areaResolutionExchange (decidePlan (areaResolutionExchangePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .tax75z51 => interpretationOf library managingSupplementTaxesCode managingSupplementTaxesPlan
      .managingSupplementTaxes .managingSupplementTaxes managingSupplementTaxes_every_paragraph (.tax75z51 (⟨2025,10,5⟩,true,17500))
  | .tax75z52 => interpretationOf library managingSupplementTaxesCode managingSupplementTaxesPlan
      .managingSupplementTaxes .managingSupplementTaxes managingSupplementTaxes_every_paragraph (.tax75z52 (changedSuppBill 3))
  | .tax75z54 => interpretationOf library managingSupplementTaxesCode managingSupplementTaxesPlan
      .managingSupplementTaxes .managingSupplementTaxes managingSupplementTaxes_every_paragraph (.tax75z54 (sellSupplement false,false))
  | .tax75z55 => interpretationOf library managingSupplementTaxesCode managingSupplementTaxesPlan
      .managingSupplementTaxes .managingSupplementTaxes managingSupplementTaxes_every_paragraph (.tax75z55 ⟨5000,true,true,5800,true,true,false,0,0⟩)
  | .tax75z60 => interpretationOf library managingSupplementTaxesCode managingSupplementTaxesPlan
      .managingSupplementTaxes .managingSupplementTaxes managingSupplementTaxes_every_paragraph (.tax75z60 (countyCostBudget 75))
  | .tax75z65 => interpretationOf library managingSupplementTaxesCode managingSupplementTaxesPlan
      .managingSupplementTaxes .managingSupplementTaxes managingSupplementTaxes_every_paragraph (.tax75z65 ⟨1983,⟨1984,1,15⟩,true,true,75000,60000⟩)
  | .tax75z70 => interpretationOf library managingSupplementTaxesCode managingSupplementTaxesPlan
      .managingSupplementTaxes .managingSupplementTaxes managingSupplementTaxes_every_paragraph (.tax75z70 (countyCostShare false))
  | .tax95 => interpretationOf library agencyGrowthAndReceiptsCode agencyGrowthAndReceiptsPlan
      .agencyGrowthAndReceipts .agencyGrowthAndReceipts agencyGrowthAndReceipts_every_paragraph (.tax95 blendedJurisdiction)
  | .tax95z2 => interpretationOf library agencyGrowthAndReceiptsCode agencyGrowthAndReceiptsPlan
      .agencyGrowthAndReceipts .agencyGrowthAndReceipts agencyGrowthAndReceipts_every_paragraph (.tax95z2 ⟨1990,100000,420000,380000,1100000,75000,22000,16000,.school,true⟩)
  | .tax95z3 => interpretationOf library agencyGrowthAndReceiptsCode agencyGrowthAndReceiptsPlan
      .agencyGrowthAndReceipts .agencyGrowthAndReceipts agencyGrowthAndReceipts_every_paragraph (.tax95z3 (shareAmongOffices false))
  | .tax96 => interpretationOf library agencyGrowthAndReceiptsCode agencyGrowthAndReceiptsPlan
      .agencyGrowthAndReceipts .agencyGrowthAndReceipts agencyGrowthAndReceipts_every_paragraph (.tax96 ⟨1979,255000,24000,8000,110000,28500,120000,80000,some ⟨1977,6,23⟩,82000,12000⟩)
  | .tax96z1 => interpretationOf library agencyGrowthAndReceiptsCode agencyGrowthAndReceiptsPlan
      .agencyGrowthAndReceipts .agencyGrowthAndReceipts agencyGrowthAndReceipts_every_paragraph (.tax96z1 (workedAuditMethod false))
  | .tax96z2 => interpretationOf library agencyGrowthAndReceiptsCode agencyGrowthAndReceiptsPlan
      .agencyGrowthAndReceipts .agencyGrowthAndReceipts agencyGrowthAndReceipts_every_paragraph (.tax96z2 ⟨2025,2024,true,false,[148000,52000],800000,760000,false⟩)
  | .tax96z5 => interpretationOf library agencyGrowthAndReceiptsCode agencyGrowthAndReceiptsPlan
      .agencyGrowthAndReceipts .agencyGrowthAndReceipts agencyGrowthAndReceipts_every_paragraph (.tax96z5 ⟨⟨2022,400000,50000,470000,52000⟩,100000,1000000,940000,⟨240000,18000,0,420000,true⟩,true⟩)
  | .tax96z11 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z11 ⟨true,2012,56000,50000,52000,50000⟩)
  | .tax96z15 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z15 (true,true,260000,19000))
  | .tax96z16 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z16 (1996,true,true,false))
  | .tax96z165 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z165 ⟨true,some ⟨1998,6,30⟩,none,1998,false⟩)
  | .tax96z18 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z18 ⟨2001,true,true,true,3000000,6000000⟩)
  | .tax96z21 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z21 (rebalanceFacts 2025))
  | .tax96z22 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z22 (1988,7500,true))
  | .tax96z23 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z23 (rebalanceFacts 2025))
  | .tax96z3 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z3 (earlyRateTest 1))
  | .tax96z31 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z31 (finalRetirementRate false))
  | .tax96z4 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z4 (projectPayment 2000))
  | .tax96z6 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z6 {projectPayment 2000 with paidOffValidated33608 := false})
  | .tax96z8 => interpretationOf library shiftedDistrictRevenueCode shiftedDistrictRevenuePlan
      .shiftedDistrictRevenue .shiftedDistrictRevenue shiftedDistrictRevenue_every_paragraph (.tax96z8 (⟨2025,8,1⟩,48000,500000,120000000,true))
  | .tax95z31 => interpretationOf library adminAssessorFinancingCode adminAssessorFinancingPlan
      .adminAssessorFinancing .adminAssessorFinancing adminAssessorFinancing_every_paragraph (.tax95z31 (newCountyAssessor 31))
  | .tax95z35 => interpretationOf library adminAssessorFinancingCode adminAssessorFinancingPlan
      .adminAssessorFinancing .adminAssessorFinancing adminAssessorFinancing_every_paragraph (.tax95z35 {newCountyAssessor 31 with fiscalStart := 2003, firstYear := 2002, resolution := ⟨2002,9,15⟩})
  | .tax95z60 => interpretationOf library adminAssessorFinancingCode adminAssessorFinancingPlan
      .adminAssessorFinancing .adminAssessorFinancing adminAssessorFinancing_every_paragraph (.tax95z60 (finalTechnologyYear 2025))
  | .tax95z5 => interpretationOf library stateCountyAssessorSupportCode stateCountyAssessorSupportPlan
      .stateCountyAssessorSupport .stateCountyAssessorSupport stateCountyAssessorSupport_every_paragraph (.tax95z5 (generalAssessorNumbers true))
  | .tax95z50 => interpretationOf library stateCountyAssessorSupportCode stateCountyAssessorSupportPlan
      .stateCountyAssessorSupport .stateCountyAssessorSupport stateCountyAssessorSupport_every_paragraph (.tax95z50 (generalAssessorNumbers false))
  | .tax97 => interpretationOf library schoolInitialEraShiftCode schoolInitialEraShiftPlan
      .schoolInitialEraShift .schoolInitialEraShift schoolInitialEraShift_every_paragraph (.tax97 (1992,600000,180000))
  | .tax97z1 => interpretationOf library schoolInitialEraShiftCode schoolInitialEraShiftPlan
      .schoolInitialEraShift .schoolInitialEraShift schoolInitialEraShift_every_paragraph (.tax97z1 (1993,610000,185000))
  | .tax97z2 => interpretationOf library schoolInitialEraShiftCode schoolInitialEraShiftPlan
      .schoolInitialEraShift .schoolInitialEraShift schoolInitialEraShift_every_paragraph (.tax97z2 (firstErafFlows 1992))
  | .tax97z21 => interpretationOf library schoolInitialEraShiftCode schoolInitialEraShiftPlan
      .schoolInitialEraShift .schoolInitialEraShift schoolInitialEraShift_every_paragraph (.tax97z21 (smallFireWork 1999999))
  | .tax97z23 => interpretationOf library schoolInitialEraShiftCode schoolInitialEraShiftPlan
      .schoolInitialEraShift .schoolInitialEraShift schoolInitialEraShift_every_paragraph (.tax97z23 (true,false,150000,135000))
  | .tax97z3 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z3 (areaShift1993 1993))
  | .tax97z31 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z31 (highFireSpending 1993 3200000))
  | .tax97z313 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z313 (highFireSpending 1995 6000000))
  | .tax97z33 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z33 ⟨1993,true,8000000,123,52000⟩)
  | .tax97z34 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z34 ⟨1993,true,85000,28000,400000,5600⟩)
  | .tax97z36 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z36 (1995,1995,480000,650000))
  | .tax97z37 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z37 (preexistingFreeLibrary false))
  | .tax97z39 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z39 (1996,"Saratoga",265000,240000))
  | .tax97z4 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z4 ⟨2025,true,true,250000,200000,4,25,false⟩)
  | .tax97z41 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z41 ⟨1996,⟨1988,4,16⟩,true,true,false,525000⟩)
  | .tax97z44 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z44 (true,2025,11500000,9650000))
  | .tax97z45 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z45 (true,true,500000,20000,32000))
  | .tax97z46 => interpretationOf library agencyAndEducationOffsetsCode agencyAndEducationOffsetsPlan
      .agencyAndEducationOffsets .agencyAndEducationOffsets agencyAndEducationOffsets_every_paragraph (.tax97z46 (true,false,500000,20000,32000))
  | .tax97z68 => interpretationOf library exchangesSalesVehicleCode exchangesSalesVehiclePlan
      .exchangesSalesVehicle .exchangesSalesVehicle exchangesSalesVehicle_every_paragraph (.tax97z68 (endExchange 2015))
  | .tax97z69 => interpretationOf library exchangesSalesVehicleCode exchangesSalesVehiclePlan
      .exchangesSalesVehicle .exchangesSalesVehicle exchangesSalesVehicle_every_paragraph (.tax97z69 ⟨10000,100,200,20000⟩)
  | .tax97z70 => interpretationOf library exchangesSalesVehicleCode exchangesSalesVehiclePlan
      .exchangesSalesVehicle .exchangesSalesVehicle exchangesSalesVehicle_every_paragraph (.tax97z70 (adjustedCityYear 2025 true))
  | .tax97z71 => interpretationOf library alternativeLocalCutsCode alternativeLocalCutsPlan
      .alternativeLocalCuts .alternativeLocalCuts alternativeLocalCuts_every_paragraph (.tax97z71 (municipalDirectCheck 1))
  | .tax97z72 => interpretationOf library alternativeLocalCutsCode alternativeLocalCutsPlan
      .alternativeLocalCuts .alternativeLocalCuts alternativeLocalCuts_every_paragraph (.tax97z72 fullDistrictBudget)
  | .tax97z73 => interpretationOf library alternativeLocalCutsCode alternativeLocalCutsPlan
      .alternativeLocalCuts .alternativeLocalCuts alternativeLocalCuts_every_paragraph (.tax97z73 (lagunaSubsidy 2007 false))
  | .tax97z76 => interpretationOf library alternativeLocalCutsCode alternativeLocalCutsPlan
      .alternativeLocalCuts .alternativeLocalCuts alternativeLocalCuts_every_paragraph (.tax97z76 (adjustedCityYear 2005 true))
  | .tax97z78 => interpretationOf library alternativeLocalCutsCode alternativeLocalCutsPlan
      .alternativeLocalCuts .alternativeLocalCuts alternativeLocalCuts_every_paragraph (.tax97z78 (true,2007,1298000))
  | .tax97z81 => interpretationOf library alternativeLocalCutsCode alternativeLocalCutsPlan
      .alternativeLocalCuts .alternativeLocalCuts alternativeLocalCuts_every_paragraph (.tax97z81 ⟨2025,2,55000000,5600000,2990000,151000,true,3600000,18000000⟩)
  | .tax98 => interpretationOf library agencyEquityShareCode agencyEquitySharePlan
      .agencyEquityShare .agencyEquityShare agencyEquityShare_every_paragraph (.tax98 (cityLedger false,testOneRefund false))
  | .tax98z01 => interpretationOf library agencyEquityShareCode agencyEquitySharePlan
      .agencyEquityShare .agencyEquityShare agencyEquityShare_every_paragraph (.tax98z01 (acceleratedSample 650001))
  | .tax98z02 => interpretationOf library agencyEquityShareCode agencyEquitySharePlan
      .agencyEquityShare .agencyEquityShare agencyEquityShare_every_paragraph (.tax98z02 (venturaLibraryArea false))
  | .tax98z1 => interpretationOf library agencyEquityShareCode agencyEquitySharePlan
      .agencyEquityShare .agencyEquityShare agencyEquityShare_every_paragraph (.tax98z1 (orangeSample 1984))
  | .tax99 => interpretationOf library areaResolutionExchangeCode areaResolutionExchangePlan
      .areaResolutionExchange .areaResolutionExchange areaResolutionExchange_every_paragraph (.tax99 (annexResolution true))
  | .tax99z01 => interpretationOf library areaResolutionExchangeCode areaResolutionExchangePlan
      .areaResolutionExchange .areaResolutionExchange areaResolutionExchange_every_paragraph (.tax99z01 (districtParticipation,agencyMove 0))
  | .tax99z02 => interpretationOf library areaResolutionExchangeCode areaResolutionExchangePlan
      .areaResolutionExchange .areaResolutionExchange areaResolutionExchange_every_paragraph (.tax99z02 (agencyTransfer 4))
  | .tax99z03 => interpretationOf library areaResolutionExchangeCode areaResolutionExchangePlan
      .areaResolutionExchange .areaResolutionExchange areaResolutionExchange_every_paragraph (.tax99z03 (riversideExample 100000))
  | .tax99z1 => interpretationOf library areaResolutionExchangeCode areaResolutionExchangePlan
      .areaResolutionExchange .areaResolutionExchange areaResolutionExchange_every_paragraph (.tax99z1 (sanitationVote true))
  | .tax99z3 => interpretationOf library areaResolutionExchangeCode areaResolutionExchangePlan
      .areaResolutionExchange .areaResolutionExchange areaResolutionExchange_every_paragraph (.tax99z3 (developmentSample 2024))

def catalog : List Code := [
  .tax75z51, .tax75z52, .tax75z54, .tax75z55, .tax75z60,
  .tax75z65, .tax75z70, .tax95, .tax95z2, .tax95z3,
  .tax96, .tax96z1, .tax96z2, .tax96z5, .tax96z11,
  .tax96z15, .tax96z16, .tax96z165, .tax96z18, .tax96z21,
  .tax96z22, .tax96z23, .tax96z3, .tax96z31, .tax96z4,
  .tax96z6, .tax96z8, .tax95z31, .tax95z35, .tax95z60,
  .tax95z5, .tax95z50, .tax97, .tax97z1, .tax97z2,
  .tax97z21, .tax97z23, .tax97z3, .tax97z31, .tax97z313,
  .tax97z33, .tax97z34, .tax97z36, .tax97z37, .tax97z39,
  .tax97z4, .tax97z41, .tax97z44, .tax97z45, .tax97z46,
  .tax97z68, .tax97z69, .tax97z70, .tax97z71, .tax97z72,
  .tax97z73, .tax97z76, .tax97z78, .tax97z81, .tax98,
  .tax98z01, .tax98z02, .tax98z1, .tax99, .tax99z01,
  .tax99z02, .tax99z03, .tax99z1, .tax99z3]
end TaxLaw.CorporateEarningsManagingSupplementTaxesLaw

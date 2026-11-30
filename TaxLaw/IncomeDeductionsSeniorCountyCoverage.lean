import TaxLaw.IncomeDeductionsSeniorCountyRules
namespace TaxLaw.IncomeDeductionsSeniorCountyLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def seniorCountyCode : ResidenceCountyLienFacts → Code
  | .secCA_20802_RTC20802_20113693 .. => .secCA_20802_RTC20802_20113693
  | .secCA_20803_RTC20803_20113693 .. => .secCA_20803_RTC20803_20113693
  | .secCA_20804_RTC20804_20113693 .. => .secCA_20804_RTC20804_20113693
  | .secCA_20808_RTC20808_20113693 .. => .secCA_20808_RTC20808_20113693
  | .secCA_20811_RTC20811_20113693 .. => .secCA_20811_RTC20811_20113693
  | .secCA_20812_RTC20812_20113693 .. => .secCA_20812_RTC20812_20113693
  | .secCA_20813_RTC20813_20113693 .. => .secCA_20813_RTC20813_20113693
  | .secCA_20814_RTC20814_20113693 .. => .secCA_20814_RTC20814_20113693
  | .secCA_20815_RTC20815_20113693 .. => .secCA_20815_RTC20815_20113693
  | .secCA_20816_RTC20816_20113693 .. => .secCA_20816_RTC20816_20113693
  | .secCA_20817_RTC20817_20113693 .. => .secCA_20817_RTC20817_20113693
  | .secCA_20821_RTC20821_20113693 .. => .secCA_20821_RTC20821_20113693
  | .secCA_20823_RTC20823_20113693 .. => .secCA_20823_RTC20823_20113693

theorem seniorCounty_every_paragraph (x : ResidenceCountyLienFacts) :
    coveredRows (seniorCountyPlan x) (seniorCountyCode x).words ∧
    consequence ⟨seniorCountyCode x,some true,.seniorCounty x⟩ = .effect (.seniorCounty (decidePlan (seniorCountyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fundSurchargeCode : SpecifiedSettlementLevyFacts → Code
  | .secCA_22000_RTC22000_20262329 .. => .secCA_22000_RTC22000_20262329

theorem fundSurcharge_every_paragraph (x : SpecifiedSettlementLevyFacts) :
    coveredRows (fundSurchargePlan x) (fundSurchargeCode x).words ∧
    consequence ⟨fundSurchargeCode x,some true,.fundSurcharge x⟩ = .effect (.fundSurcharge (decidePlan (fundSurchargePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def roomsTaxCode : TemporaryLocalOccupancyFacts → Code
  | .secCA_7280_RTC7280_20049361_5 .. => .secCA_7280_RTC7280_20049361_5
  | .secCA_7281_RTC7281_19711 .. => .secCA_7281_RTC7281_19711
  | .secCA_7280_5_RTC7280_5_19876653 .. => .secCA_7280_5_RTC7280_5_19876653
  | .secCA_7283_5_RTC7283_5_20049362 .. => .secCA_7283_5_RTC7283_5_20049362

theorem roomsTax_every_paragraph (x : TemporaryLocalOccupancyFacts) :
    coveredRows (roomsTaxPlan x) (roomsTaxCode x).words ∧
    consequence ⟨roomsTaxCode x,some true,.roomsTax x⟩ = .effect (.roomsTax (decidePlan (roomsTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def commercialLicensesCode : CountyBusinessesFacts → Code
  | .secCA_7284_RTC7284_19904666 .. => .secCA_7284_RTC7284_19904666
  | .secCA_7284_1_RTC7284_1_19966922 .. => .secCA_7284_1_RTC7284_1_19966922
  | .secCA_7284_3_RTC7284_3_20122133 .. => .secCA_7284_3_RTC7284_3_20122133
  | .secCA_7284_5_RTC7284_5_20192381 .. => .secCA_7284_5_RTC7284_5_20192381
  | .secCA_7284_6_RTC7284_6_2021615413 .. => .secCA_7284_6_RTC7284_6_2021615413
  | .secCA_7284_7_RTC7284_7_2021615414 .. => .secCA_7284_7_RTC7284_7_2021615414
  | .secCA_7284_9_RTC7284_9_2018611 .. => .secCA_7284_9_RTC7284_9_2018611
  | .secCA_7284_12_RTC7284_12_2018611 .. => .secCA_7284_12_RTC7284_12_2018611
  | .secCA_7284_15_RTC7284_15_2018611 .. => .secCA_7284_15_RTC7284_15_2018611
  | .secCA_7284_10_RTC7284_10_2021615415 .. => .secCA_7284_10_RTC7284_10_2021615415
  | .secCA_7284_10_RTC7284_10_2021615416 .. => .secCA_7284_10_RTC7284_10_2021615416

theorem commercialLicenses_every_paragraph (x : CountyBusinessesFacts) :
    coveredRows (commercialLicensesPlan x) (commercialLicensesCode x).words ∧
    consequence ⟨commercialLicensesCode x,some true,.commercialLicenses x⟩ = .effect (.commercialLicenses (decidePlan (commercialLicensesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyPurposesCode : LocalFinanceAndPaintFacts → Code
  | .secCA_7287_RTC7287_199014111 .. => .secCA_7287_RTC7287_199014111
  | .secCA_7287_2_RTC7287_2_199014111 .. => .secCA_7287_2_RTC7287_2_199014111
  | .secCA_7287_6_RTC7287_6_199014111 .. => .secCA_7287_6_RTC7287_6_199014111
  | .secCA_7287_10_RTC7287_10_199014111 .. => .secCA_7287_10_RTC7287_10_199014111
  | .secCA_7288_1_RTC7288_1_199110242 .. => .secCA_7288_1_RTC7288_1_199110242
  | .secCA_7288_2_RTC7288_2_199110242 .. => .secCA_7288_2_RTC7288_2_199110242
  | .secCA_7288_3_RTC7288_3_20012517 .. => .secCA_7288_3_RTC7288_3_20012517
  | .secCA_7288_4_RTC7288_4_199110242 .. => .secCA_7288_4_RTC7288_4_199110242
  | .secCA_7288_6_RTC7288_6_199110242 .. => .secCA_7288_6_RTC7288_6_199110242

theorem countyPurposes_every_paragraph (x : LocalFinanceAndPaintFacts) :
    coveredRows (countyPurposesPlan x) (countyPurposesCode x).words ∧
    consequence ⟨countyPurposesCode x,some true,.countyPurposes x⟩ = .effect (.countyPurposes (decidePlan (countyPurposesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def uniformBillsCode : UniformLocalTaxFacts → Code
  | .secCA_7202_RTC7202_200324_16 .. => .secCA_7202_RTC7202_200324_16
  | .secCA_7203_1_RTC7203_1_200461010 .. => .secCA_7203_1_RTC7203_1_200461010
  | .secCA_7203_RTC7203_200324_18 .. => .secCA_7203_RTC7203_200324_18
  | .secCA_7205_1_RTC7205_1_200277542 .. => .secCA_7205_1_RTC7205_1_200277542
  | .secCA_7204_03_RTC7204_03_20053911 .. => .secCA_7204_03_RTC7204_03_20053911
  | .secCA_7213_RTC7213_20248421 .. => .secCA_7213_RTC7213_20248421

theorem uniformBills_every_paragraph (x : UniformLocalTaxFacts) :
    coveredRows (uniformBillsPlan x) (uniformBillsCode x).words ∧
    consequence ⟨uniformBillsCode x,some true,.uniformBills x⟩ = .effect (.uniformBills (decidePlan (uniformBillsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def haulingCode : MotorCarrierDutiesFacts → Code
  | .secCA_7231_RTC7231_19976526 .. => .secCA_7231_RTC7231_19976526
  | .secCA_7232_RTC7232_2007661 .. => .secCA_7232_RTC7232_2007661
  | .secCA_7234_RTC7234_1996104248 .. => .secCA_7234_RTC7234_1996104248
  | .secCA_7235_RTC7235_20135002 .. => .secCA_7235_RTC7235_20135002
  | .secCA_7236_RTC7236_20135004 .. => .secCA_7236_RTC7236_20135004

theorem hauling_every_paragraph (x : MotorCarrierDutiesFacts) :
    coveredRows (haulingPlan x) (haulingCode x).words ∧
    consequence ⟨haulingCode x,some true,.hauling x⟩ = .effect (.hauling (decidePlan (haulingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def aerospaceAwardsCode : HistoricalLocalRefundFacts → Code
  | .secCA_7204_2_RTC7204_2_19928025 .. => .secCA_7204_2_RTC7204_2_19928025

theorem aerospaceAwards_every_paragraph (x : HistoricalLocalRefundFacts) :
    coveredRows (aerospaceAwardsPlan x) (aerospaceAwardsCode x).words ∧
    consequence ⟨aerospaceAwardsCode x,some true,.aerospaceAwards x⟩ = .effect (.aerospaceAwards (decidePlan (aerospaceAwardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def claimLienCode : PropertyRollDeclarationFacts → Code
  | .secCA_253_5_RTC253_5_19741107 .. => .secCA_253_5_RTC253_5_19741107
  | .secCA_255_RTC255_19979413 .. => .secCA_255_RTC255_19979413
  | .secCA_255_2_RTC255_2_19916464 .. => .secCA_255_2_RTC255_2_19916464
  | .secCA_255_1_RTC255_1_1971147 .. => .secCA_255_1_RTC255_1_1971147
  | .secCA_275_RTC275_19979417 .. => .secCA_275_RTC275_19979417
  | .secCA_256_RTC256_1976681 .. => .secCA_256_RTC256_1976681
  | .secCA_256_5_RTC256_5_1966147 .. => .secCA_256_5_RTC256_5_1966147
  | .secCA_256_6_RTC256_6_20036044 .. => .secCA_256_6_RTC256_6_20036044
  | .secCA_257_RTC257_20022143 .. => .secCA_257_RTC257_20022143
  | .secCA_257_1_RTC257_1_19833123 .. => .secCA_257_1_RTC257_1_19833123
  | .secCA_258_RTC258_1963244 .. => .secCA_258_RTC258_1963244
  | .secCA_259_10_RTC259_10_1974186 .. => .secCA_259_10_RTC259_10_1974186
  | .secCA_256_7_RTC256_7_20036045 .. => .secCA_256_7_RTC256_7_20036045
  | .secCA_282_RTC282_1967148 .. => .secCA_282_RTC282_1967148
  | .secCA_285_RTC285_199549912 .. => .secCA_285_RTC285_199549912
  | .secCA_287_RTC287_20255494 .. => .secCA_287_RTC287_20255494
  | .secCA_327_RTC327_2023131204 .. => .secCA_327_RTC327_2023131204

theorem claimLien_every_paragraph (x : PropertyRollDeclarationFacts) :
    coveredRows (claimLienPlan x) (claimLienCode x).words ∧
    consequence ⟨claimLienCode x,some true,.claimLien x⟩ = .effect (.claimLien (decidePlan (claimLienPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def veteranFilingCode : ParcelVeteranDeadlinesFacts → Code
  | .secCA_252_RTC252_1969143 .. => .secCA_252_RTC252_1969143
  | .secCA_277_RTC277_20214301 .. => .secCA_277_RTC277_20214301
  | .secCA_273_5_RTC273_5_19979416 .. => .secCA_273_5_RTC273_5_19979416
  | .secCA_276_RTC276_2010328211 .. => .secCA_276_RTC276_2010328211
  | .secCA_276_1_RTC276_1_20101501 .. => .secCA_276_1_RTC276_1_20101501
  | .secCA_276_2_RTC276_2_20113519 .. => .secCA_276_2_RTC276_2_20113519
  | .secCA_276_3_RTC276_3_200277524 .. => .secCA_276_3_RTC276_3_200277524
  | .secCA_279_RTC279_20112022 .. => .secCA_279_RTC279_20112022
  | .secCA_279_5_RTC279_5_198041110 .. => .secCA_279_5_RTC279_5_198041110

theorem veteranFiling_every_paragraph (x : ParcelVeteranDeadlinesFacts) :
    coveredRows (veteranFilingPlan x) (veteranFilingCode x).words ∧
    consequence ⟨veteranFilingCode x,some true,.veteranFiling x⟩ = .effect (.veteranFiling (decidePlan (veteranFilingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localOrganizationCode : CountyExemptPropertyFacts → Code
  | .secCA_230_RTC230_20006012 .. => .secCA_230_RTC230_20006012
  | .secCA_231_RTC231_200347112 .. => .secCA_231_RTC231_200347112
  | .secCA_232_RTC232_19741405 .. => .secCA_232_RTC232_19741405
  | .secCA_236_RTC236_198812961 .. => .secCA_236_RTC236_198812961
  | .secCA_236_5_RTC236_5_20016091 .. => .secCA_236_5_RTC236_5_20016091
  | .secCA_251_RTC251_198812714 .. => .secCA_251_RTC251_198812714
  | .secCA_241_RTC241_20011611 .. => .secCA_241_RTC241_20011611
  | .secCA_242_RTC242_202480119 .. => .secCA_242_RTC242_202480119
  | .secCA_254_5_RTC254_5_20183756 .. => .secCA_254_5_RTC254_5_20183756
  | .secCA_254_6_RTC254_6_20183757 .. => .secCA_254_6_RTC254_6_20183757
  | .secCA_261_RTC261_198467816 .. => .secCA_261_RTC261_198467816

theorem localOrganization_every_paragraph (x : CountyExemptPropertyFacts) :
    coveredRows (localOrganizationPlan x) (localOrganizationCode x).words ∧
    consequence ⟨localOrganizationCode x,some true,.localOrganization x⟩ = .effect (.localOrganization (decidePlan (localOrganizationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fiscalConcessionCode : CommunityPropertyFilingFacts → Code
  | .secCA_270_RTC270_200277517 .. => .secCA_270_RTC270_200277517
  | .secCA_272_RTC272_200347112_5 .. => .secCA_272_RTC272_200347112_5
  | .secCA_271_RTC271_2025723 .. => .secCA_271_RTC271_2025723
  | .secCA_271_RTC271_20033162 .. => .secCA_271_RTC271_20033162
  | .secCA_271_5_RTC271_5_2025724 .. => .secCA_271_5_RTC271_5_2025724
  | .secCA_271_5_RTC271_5_20113518 .. => .secCA_271_5_RTC271_5_20113518

theorem fiscalConcession_every_paragraph (x : CommunityPropertyFilingFacts) :
    coveredRows (fiscalConcessionPlan x) (fiscalConcessionCode x).words ∧
    consequence ⟨fiscalConcessionCode x,some true,.fiscalConcession x⟩ = .effect (.fiscalConcession (decidePlan (fiscalConcessionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .secCA_20802_RTC20802_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20802_RTC20802_20113693 (proceedsForCounty 10500))
  | .secCA_20803_RTC20803_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20803_RTC20803_20113693 (proceedsForCounty 10500))
  | .secCA_20804_RTC20804_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20804_RTC20804_20113693 (proceedsForCounty 10500))
  | .secCA_20808_RTC20808_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20808_RTC20808_20113693 (proceedsForCounty 10500))
  | .secCA_20811_RTC20811_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20811_RTC20811_20113693 (proceedsForCounty 10500))
  | .secCA_20812_RTC20812_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20812_RTC20812_20113693 (proceedsForCounty 10500))
  | .secCA_20813_RTC20813_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20813_RTC20813_20113693 (refinancedCounty 500))
  | .secCA_20814_RTC20814_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20814_RTC20814_20113693 (refinancedCounty 500))
  | .secCA_20815_RTC20815_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20815_RTC20815_20113693 (refinancedCounty 500))
  | .secCA_20816_RTC20816_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20816_RTC20816_20113693 (refinancedCounty 500))
  | .secCA_20817_RTC20817_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20817_RTC20817_20113693 (refinancedCounty 500))
  | .secCA_20821_RTC20821_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20821_RTC20821_20113693 (refinancedCounty 500))
  | .secCA_20823_RTC20823_20113693 => interpretationOf library seniorCountyCode seniorCountyPlan
      .seniorCounty .seniorCounty seniorCounty_every_paragraph (.secCA_20823_RTC20823_20113693 (refinancedCounty 500))
  | .secCA_22000_RTC22000_20262329 => interpretationOf library fundSurchargeCode fundSurchargePlan
      .fundSurcharge .fundSurcharge fundSurcharge_every_paragraph (.secCA_22000_RTC22000_20262329 (fundShare 2026 false))
  | .secCA_7280_RTC7280_20049361_5 => interpretationOf library roomsTaxCode roomsTaxPlan
      .roomsTax .roomsTax roomsTax_every_paragraph (.secCA_7280_RTC7280_20049361_5 (roomExchange true))
  | .secCA_7281_RTC7281_19711 => interpretationOf library roomsTaxCode roomsTaxPlan
      .roomsTax .roomsTax roomsTax_every_paragraph (.secCA_7281_RTC7281_19711 (workerRent))
  | .secCA_7280_5_RTC7280_5_19876653 => interpretationOf library roomsTaxCode roomsTaxPlan
      .roomsTax .roomsTax roomsTax_every_paragraph (.secCA_7280_5_RTC7280_5_19876653 (agencyStay))
  | .secCA_7283_5_RTC7283_5_20049362 => interpretationOf library roomsTaxCode roomsTaxPlan
      .roomsTax .roomsTax roomsTax_every_paragraph (.secCA_7283_5_RTC7283_5_20049362 (TaxLaw.Levy.hotelAudit 91 0))
  | .secCA_7284_RTC7284_19904666 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_RTC7284_19904666 (licenseCase false))
  | .secCA_7284_1_RTC7284_1_19966922 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_1_RTC7284_1_19966922 (licenseCase false))
  | .secCA_7284_3_RTC7284_3_20122133 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_3_RTC7284_3_20122133 (localPower 2026 450000))
  | .secCA_7284_5_RTC7284_5_20192381 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_5_RTC7284_5_20192381 (localPower 2026 450000))
  | .secCA_7284_6_RTC7284_6_2021615413 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_6_RTC7284_6_2021615413 (utilityWorker))
  | .secCA_7284_7_RTC7284_7_2021615414 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_7_RTC7284_7_2021615414 (utilityWorker))
  | .secCA_7284_9_RTC7284_9_2018611 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_9_RTC7284_9_2018611 (contestedFood .foodOrIngredient))
  | .secCA_7284_12_RTC7284_12_2018611 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_12_RTC7284_12_2018611 (contestedFood .foodOrIngredient))
  | .secCA_7284_15_RTC7284_15_2018611 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_15_RTC7284_15_2018611 (contestedFood .foodOrIngredient))
  | .secCA_7284_10_RTC7284_10_2021615415 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_10_RTC7284_10_2021615415 (contestedFood .cannabis))
  | .secCA_7284_10_RTC7284_10_2021615416 => interpretationOf library commercialLicensesCode commercialLicensesPlan
      .commercialLicenses .commercialLicenses commercialLicenses_every_paragraph (.secCA_7284_10_RTC7284_10_2021615416 (contestedFood .cannabis))
  | .secCA_7287_RTC7287_199014111 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7287_RTC7287_199014111 (shopMarkers 500))
  | .secCA_7287_2_RTC7287_2_199014111 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7287_2_RTC7287_2_199014111 (shopMarkers 500))
  | .secCA_7287_6_RTC7287_6_199014111 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7287_6_RTC7287_6_199014111 (shopMarkers 500))
  | .secCA_7287_10_RTC7287_10_199014111 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7287_10_RTC7287_10_199014111 (shopMarkers 500))
  | .secCA_7288_1_RTC7288_1_199110242 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7288_1_RTC7288_1_199110242 (schoolPlan 1200))
  | .secCA_7288_2_RTC7288_2_199110242 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7288_2_RTC7288_2_199110242 (schoolPlan 1200))
  | .secCA_7288_3_RTC7288_3_20012517 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7288_3_RTC7288_3_20012517 (schoolPlan 1200))
  | .secCA_7288_4_RTC7288_4_199110242 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7288_4_RTC7288_4_199110242 (schoolPlan 1200))
  | .secCA_7288_6_RTC7288_6_199110242 => interpretationOf library countyPurposesCode countyPurposesPlan
      .countyPurposes .countyPurposes countyPurposes_every_paragraph (.secCA_7288_6_RTC7288_6_199110242 (schoolPlan 1200))
  | .secCA_7202_RTC7202_200324_16 => interpretationOf library uniformBillsCode uniformBillsPlan
      .uniformBills .uniformBills uniformBills_every_paragraph (.secCA_7202_RTC7202_200324_16 (countyCarrier 2015 false))
  | .secCA_7203_1_RTC7203_1_200461010 => interpretationOf library uniformBillsCode uniformBillsPlan
      .uniformBills .uniformBills uniformBills_every_paragraph (.secCA_7203_1_RTC7203_1_200461010 (countyCarrier 2015 false))
  | .secCA_7203_RTC7203_200324_18 => interpretationOf library uniformBillsCode uniformBillsPlan
      .uniformBills .uniformBills uniformBills_every_paragraph (.secCA_7203_RTC7203_200324_18 ({countyCarrier 2025 false with sale:={TaxLaw.Local.transport true false with useInsteadOfSale:=true}}))
  | .secCA_7205_1_RTC7205_1_200277542 => interpretationOf library uniformBillsCode uniformBillsPlan
      .uniformBills .uniformBills uniformBills_every_paragraph (.secCA_7205_1_RTC7205_1_200277542 (motorLease 1))
  | .secCA_7204_03_RTC7204_03_20053911 => interpretationOf library uniformBillsCode uniformBillsPlan
      .uniformBills .uniformBills uniformBills_every_paragraph (.secCA_7204_03_RTC7204_03_20053911 (TaxLaw.Local.terminal .sfo))
  | .secCA_7213_RTC7213_20248421 => interpretationOf library uniformBillsCode uniformBillsPlan
      .uniformBills .uniformBills uniformBills_every_paragraph (.secCA_7213_RTC7213_20248421 (reportingNotice .granted))
  | .secCA_7231_RTC7231_19976526 => interpretationOf library haulingCode haulingPlan
      .hauling .hauling hauling_every_paragraph (.secCA_7231_RTC7231_19976526 (hauler (some 25)))
  | .secCA_7232_RTC7232_2007661 => interpretationOf library haulingCode haulingPlan
      .hauling .hauling hauling_every_paragraph (.secCA_7232_RTC7232_2007661 (hauler (some 25)))
  | .secCA_7234_RTC7234_1996104248 => interpretationOf library haulingCode haulingPlan
      .hauling .hauling hauling_every_paragraph (.secCA_7234_RTC7234_1996104248 (hauler (some 25)))
  | .secCA_7235_RTC7235_20135002 => interpretationOf library haulingCode haulingPlan
      .hauling .hauling hauling_every_paragraph (.secCA_7235_RTC7235_20135002 (hauler (some 25)))
  | .secCA_7236_RTC7236_20135004 => interpretationOf library haulingCode haulingPlan
      .hauling .hauling hauling_every_paragraph (.secCA_7236_RTC7236_20135004 (hauler (some 25)))
  | .secCA_7204_2_RTC7204_2_19928025 => interpretationOf library aerospaceAwardsCode aerospaceAwardsPlan
      .aerospaceAwards .aerospaceAwards aerospaceAwards_every_paragraph (.secCA_7204_2_RTC7204_2_19928025 (contractorCut false .location))
  | .secCA_253_5_RTC253_5_19741107 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_253_5_RTC253_5_19741107 (occupiedTitle))
  | .secCA_255_RTC255_19979413 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_255_RTC255_19979413 (winterFiling 10))
  | .secCA_255_2_RTC255_2_19916464 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_255_2_RTC255_2_19916464 (winterFiling 10))
  | .secCA_255_1_RTC255_1_1971147 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_255_1_RTC255_1_1971147 (lateSignature))
  | .secCA_275_RTC275_19979417 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_275_RTC275_19979417 (lateOnRoll 10))
  | .secCA_256_RTC256_1976681 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_256_RTC256_1976681 (convertedMeetingHouse 300000))
  | .secCA_256_5_RTC256_5_1966147 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_256_5_RTC256_5_1966147 (convertedMeetingHouse 300000))
  | .secCA_256_6_RTC256_6_20036044 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_256_6_RTC256_6_20036044 (convertedMeetingHouse 300000))
  | .secCA_257_RTC257_20022143 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_257_RTC257_20022143 (convertedMeetingHouse 300000))
  | .secCA_257_1_RTC257_1_19833123 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_257_1_RTC257_1_19833123 (convertedMeetingHouse 300000))
  | .secCA_258_RTC258_1963244 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_258_RTC258_1963244 (convertedMeetingHouse 300000))
  | .secCA_259_10_RTC259_10_1974186 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_259_10_RTC259_10_1974186 (municipalSchool))
  | .secCA_256_7_RTC256_7_20036045 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_256_7_RTC256_7_20036045 (pioneerBurial))
  | .secCA_282_RTC282_1967148 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_282_RTC282_1967148 (requestPapers))
  | .secCA_285_RTC285_199549912 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_285_RTC285_199549912 (firstAuditCounty))
  | .secCA_287_RTC287_20255494 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_287_RTC287_20255494 (rebuildEaton 2033 none))
  | .secCA_327_RTC327_2023131204 => interpretationOf library claimLienCode claimLienPlan
      .claimLien .claimLien claimLien_every_paragraph (.secCA_327_RTC327_2023131204 (unrecordedPage))
  | .secCA_252_RTC252_1969143 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_252_RTC252_1969143 (representativeAffidavit))
  | .secCA_277_RTC277_20214301 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_277_RTC277_20214301 (representativeAffidavit))
  | .secCA_273_5_RTC273_5_19979416 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_273_5_RTC273_5_19979416 (ordinaryWinterClaim))
  | .secCA_276_RTC276_2010328211 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_276_RTC276_2010328211 (disabledAnnual 10))
  | .secCA_276_1_RTC276_1_20101501 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_276_1_RTC276_1_20101501 (ParcelClaims.delayedClaim 4))
  | .secCA_276_2_RTC276_2_20113519 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_276_2_RTC276_2_20113519 (newDisabled))
  | .secCA_276_3_RTC276_3_200277524 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_276_3_RTC276_3_200277524 (shelteredVeteran))
  | .secCA_279_RTC279_20112022 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_279_RTC279_20112022 (shelteredVeteran))
  | .secCA_279_5_RTC279_5_198041110 => interpretationOf library veteranFilingCode veteranFilingPlan
      .veteranFiling .veteranFiling veteranFiling_every_paragraph (.secCA_279_5_RTC279_5_198041110 (julyBuyer 1))
  | .secCA_230_RTC230_20006012 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_230_RTC230_20006012 (oldFerry 40001))
  | .secCA_231_RTC231_200347112 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_231_RTC231_200347112 (parkRent 1969))
  | .secCA_232_RTC232_19741405 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_232_RTC232_19741405 (oceanCargo))
  | .secCA_236_RTC236_198812961 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_236_RTC236_198812961 (nonprofitTransfer 419))
  | .secCA_236_5_RTC236_5_20016091 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_236_5_RTC236_5_20016091 (nonprofitTransfer 419))
  | .secCA_251_RTC251_198812714 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_251_RTC251_198812714 (nonprofitTransfer 419))
  | .secCA_241_RTC241_20011611 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_241_RTC241_20011611 (toolBox))
  | .secCA_242_RTC242_202480119 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_242_RTC242_202480119 (abandonedFlight 2029))
  | .secCA_254_5_RTC254_5_20183756 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_254_5_RTC254_5_20183756 (renewedProperty false))
  | .secCA_254_6_RTC254_6_20183757 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_254_6_RTC254_6_20183757 ((renewedProperty true).certificate))
  | .secCA_261_RTC261_198467816 => interpretationOf library localOrganizationCode localOrganizationPlan
      .localOrganization .localOrganization localOrganization_every_paragraph (.secCA_261_RTC261_198467816 (waterTitle))
  | .secCA_270_RTC270_200277517 => interpretationOf library fiscalConcessionCode fiscalConcessionPlan
      .fiscalConcession .fiscalConcession fiscalConcession_every_paragraph (.secCA_270_RTC270_200277517 (delayedAnnualReturn))
  | .secCA_272_RTC272_200347112_5 => interpretationOf library fiscalConcessionCode fiscalConcessionPlan
      .fiscalConcession .fiscalConcession fiscalConcession_every_paragraph (.secCA_272_RTC272_200347112_5 (clinicDeadline true))
  | .secCA_271_RTC271_2025723 => interpretationOf library fiscalConcessionCode fiscalConcessionPlan
      .fiscalConcession .fiscalConcession fiscalConcession_every_paragraph (.secCA_271_RTC271_2025723 (newExemptSchool 2026))
  | .secCA_271_RTC271_20033162 => interpretationOf library fiscalConcessionCode fiscalConcessionPlan
      .fiscalConcession .fiscalConcession fiscalConcession_every_paragraph (.secCA_271_RTC271_20033162 (clinicDeadline true))
  | .secCA_271_5_RTC271_5_2025724 => interpretationOf library fiscalConcessionCode fiscalConcessionPlan
      .fiscalConcession .fiscalConcession fiscalConcession_every_paragraph (.secCA_271_5_RTC271_5_2025724 (schoolSale 2026))
  | .secCA_271_5_RTC271_5_20113518 => interpretationOf library fiscalConcessionCode fiscalConcessionPlan
      .fiscalConcession .fiscalConcession fiscalConcession_every_paragraph (.secCA_271_5_RTC271_5_20113518 (schoolSale 2025))

def catalog : List Code := [
  .secCA_20802_RTC20802_20113693, .secCA_20803_RTC20803_20113693, .secCA_20804_RTC20804_20113693, .secCA_20808_RTC20808_20113693, .secCA_20811_RTC20811_20113693,
  .secCA_20812_RTC20812_20113693, .secCA_20813_RTC20813_20113693, .secCA_20814_RTC20814_20113693, .secCA_20815_RTC20815_20113693, .secCA_20816_RTC20816_20113693,
  .secCA_20817_RTC20817_20113693, .secCA_20821_RTC20821_20113693, .secCA_20823_RTC20823_20113693, .secCA_22000_RTC22000_20262329, .secCA_7280_RTC7280_20049361_5,
  .secCA_7281_RTC7281_19711, .secCA_7280_5_RTC7280_5_19876653, .secCA_7283_5_RTC7283_5_20049362, .secCA_7284_RTC7284_19904666, .secCA_7284_1_RTC7284_1_19966922,
  .secCA_7284_3_RTC7284_3_20122133, .secCA_7284_5_RTC7284_5_20192381, .secCA_7284_6_RTC7284_6_2021615413, .secCA_7284_7_RTC7284_7_2021615414, .secCA_7284_9_RTC7284_9_2018611,
  .secCA_7284_12_RTC7284_12_2018611, .secCA_7284_15_RTC7284_15_2018611, .secCA_7284_10_RTC7284_10_2021615415, .secCA_7284_10_RTC7284_10_2021615416, .secCA_7287_RTC7287_199014111,
  .secCA_7287_2_RTC7287_2_199014111, .secCA_7287_6_RTC7287_6_199014111, .secCA_7287_10_RTC7287_10_199014111, .secCA_7288_1_RTC7288_1_199110242, .secCA_7288_2_RTC7288_2_199110242,
  .secCA_7288_3_RTC7288_3_20012517, .secCA_7288_4_RTC7288_4_199110242, .secCA_7288_6_RTC7288_6_199110242, .secCA_7202_RTC7202_200324_16, .secCA_7203_1_RTC7203_1_200461010,
  .secCA_7203_RTC7203_200324_18, .secCA_7205_1_RTC7205_1_200277542, .secCA_7204_03_RTC7204_03_20053911, .secCA_7213_RTC7213_20248421, .secCA_7231_RTC7231_19976526,
  .secCA_7232_RTC7232_2007661, .secCA_7234_RTC7234_1996104248, .secCA_7235_RTC7235_20135002, .secCA_7236_RTC7236_20135004, .secCA_7204_2_RTC7204_2_19928025,
  .secCA_253_5_RTC253_5_19741107, .secCA_255_RTC255_19979413, .secCA_255_2_RTC255_2_19916464, .secCA_255_1_RTC255_1_1971147, .secCA_275_RTC275_19979417,
  .secCA_256_RTC256_1976681, .secCA_256_5_RTC256_5_1966147, .secCA_256_6_RTC256_6_20036044, .secCA_257_RTC257_20022143, .secCA_257_1_RTC257_1_19833123,
  .secCA_258_RTC258_1963244, .secCA_259_10_RTC259_10_1974186, .secCA_256_7_RTC256_7_20036045, .secCA_282_RTC282_1967148, .secCA_285_RTC285_199549912,
  .secCA_287_RTC287_20255494, .secCA_327_RTC327_2023131204, .secCA_252_RTC252_1969143, .secCA_277_RTC277_20214301, .secCA_273_5_RTC273_5_19979416,
  .secCA_276_RTC276_2010328211, .secCA_276_1_RTC276_1_20101501, .secCA_276_2_RTC276_2_20113519, .secCA_276_3_RTC276_3_200277524, .secCA_279_RTC279_20112022,
  .secCA_279_5_RTC279_5_198041110, .secCA_230_RTC230_20006012, .secCA_231_RTC231_200347112, .secCA_232_RTC232_19741405, .secCA_236_RTC236_198812961,
  .secCA_236_5_RTC236_5_20016091, .secCA_251_RTC251_198812714, .secCA_241_RTC241_20011611, .secCA_242_RTC242_202480119, .secCA_254_5_RTC254_5_20183756,
  .secCA_254_6_RTC254_6_20183757, .secCA_261_RTC261_198467816, .secCA_270_RTC270_200277517, .secCA_272_RTC272_200347112_5, .secCA_271_RTC271_2025723,
  .secCA_271_RTC271_20033162, .secCA_271_5_RTC271_5_2025724, .secCA_271_5_RTC271_5_20113518]
end TaxLaw.IncomeDeductionsSeniorCountyLaw

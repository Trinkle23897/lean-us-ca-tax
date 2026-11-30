import TaxLaw.BusinessCreditsAnnualVehicleLicensesRules
namespace TaxLaw.BusinessCreditsAnnualVehicleLicensesLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def annualVehicleLicensesCode : AnnualVehicleLicensesQuestion → Code
  | .vehicleDue10752 .. => .vehicleDue10752
  | .vehicleDue10753 .. => .vehicleDue10753
  | .vehicleDue10757 .. => .vehicleDue10757
  | .vehicleDue10758 .. => .vehicleDue10758
  | .vehicleDue10759 .. => .vehicleDue10759
  | .vehicleDue10760 .. => .vehicleDue10760
  | .vehicleDue10782 .. => .vehicleDue10782
  | .vehicleDue10784 .. => .vehicleDue10784
  | .vehicleDue10785 .. => .vehicleDue10785
  | .vehicleDue10788 .. => .vehicleDue10788
  | .vehicleDue10789 .. => .vehicleDue10789
  | .vehicleDue11050 .. => .vehicleDue11050
  | .vehicleDue11051 .. => .vehicleDue11051
  | .vehicleDue11052 .. => .vehicleDue11052
  | .vehicleDue10783A .. => .vehicleDue10783A
  | .vehicleDue10783B .. => .vehicleDue10783B
  | .vehicleDue10783_2A .. => .vehicleDue10783_2A
  | .vehicleDue10783_2B .. => .vehicleDue10783_2B
  | .vehicleDue10752_1 .. => .vehicleDue10752_1
  | .vehicleDue10752_2 .. => .vehicleDue10752_2
  | .vehicleDue10752_5 .. => .vehicleDue10752_5
  | .vehicleDue10753_2 .. => .vehicleDue10753_2
  | .vehicleDue10753_3 .. => .vehicleDue10753_3
  | .vehicleDue10753_4 .. => .vehicleDue10753_4
  | .vehicleDue10753_6 .. => .vehicleDue10753_6
  | .vehicleDue10753_7 .. => .vehicleDue10753_7

theorem annualVehicleLicenses_every_paragraph (x : AnnualVehicleLicensesQuestion) :
    coveredRows (annualVehicleLicensesPlan x) (annualVehicleLicensesCode x).words ∧
    consequence ⟨annualVehicleLicensesCode x,some true,.annualVehicleLicenses x⟩ = .effect (.annualVehicleLicenses (decidePlan (annualVehicleLicensesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def vehiclePaymentsCode : VehiclePaymentsQuestion → Code
  | .vehicleCollect10770 .. => .vehicleCollect10770
  | .vehicleCollect10851 .. => .vehicleCollect10851
  | .vehicleCollect10856 .. => .vehicleCollect10856
  | .vehicleCollect10858 .. => .vehicleCollect10858
  | .vehicleCollect10879 .. => .vehicleCollect10879
  | .vehicleCollect10902 .. => .vehicleCollect10902

theorem vehiclePayments_every_paragraph (x : VehiclePaymentsQuestion) :
    coveredRows (vehiclePaymentsPlan x) (vehiclePaymentsCode x).words ∧
    consequence ⟨vehiclePaymentsCode x,some true,.vehiclePayments x⟩ = .effect (.vehiclePayments (decidePlan (vehiclePaymentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def motorFeeDistributionsCode : MotorFeeDistributionsQuestion → Code
  | .motorRevenue11001 .. => .motorRevenue11001
  | .motorRevenue11003 .. => .motorRevenue11003
  | .motorRevenue11004 .. => .motorRevenue11004
  | .motorRevenue11005 .. => .motorRevenue11005
  | .motorRevenue11006 .. => .motorRevenue11006
  | .motorRevenue11053 .. => .motorRevenue11053
  | .motorRevenue10754_11 .. => .motorRevenue10754_11
  | .motorRevenue11001_5 .. => .motorRevenue11001_5
  | .motorRevenue11004_5 .. => .motorRevenue11004_5
  | .motorRevenue11005_1 .. => .motorRevenue11005_1
  | .motorRevenue11005_3 .. => .motorRevenue11005_3
  | .motorRevenue11005_4 .. => .motorRevenue11005_4
  | .motorRevenue11005_6 .. => .motorRevenue11005_6

theorem motorFeeDistributions_every_paragraph (x : MotorFeeDistributionsQuestion) :
    coveredRows (motorFeeDistributionsPlan x) (motorFeeDistributionsCode x).words ∧
    consequence ⟨motorFeeDistributionsCode x,some true,.motorFeeDistributions x⟩ = .effect (.motorFeeDistributions (decidePlan (motorFeeDistributionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def railcarValuationCode : RailcarValuationQuestion → Code
  | .railAssessment11203 .. => .railAssessment11203
  | .railAssessment11271 .. => .railAssessment11271
  | .railAssessment11273 .. => .railAssessment11273
  | .railAssessment11292 .. => .railAssessment11292
  | .railAssessment11294 .. => .railAssessment11294
  | .railAssessment11316 .. => .railAssessment11316
  | .railAssessment11317 .. => .railAssessment11317
  | .railAssessment11338 .. => .railAssessment11338
  | .railAssessment11339 .. => .railAssessment11339
  | .railAssessment11340 .. => .railAssessment11340
  | .railAssessment11341 .. => .railAssessment11341
  | .railAssessment11403 .. => .railAssessment11403
  | .railAssessment11407 .. => .railAssessment11407
  | .railAssessment11533 .. => .railAssessment11533
  | .railAssessment11597 .. => .railAssessment11597
  | .railAssessment11655 .. => .railAssessment11655

theorem railcarValuation_every_paragraph (x : RailcarValuationQuestion) :
    coveredRows (railcarValuationPlan x) (railcarValuationCode x).words ∧
    consequence ⟨railcarValuationCode x,some true,.railcarValuation x⟩ = .effect (.railcarValuation (decidePlan (railcarValuationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localVehicleAssessmentsCode : LocalVehicleAssessmentsQuestion → Code
  | .countyAssessment11103 .. => .countyAssessment11103
  | .countyAssessment11106 .. => .countyAssessment11106
  | .countyAssessment11151 .. => .countyAssessment11151
  | .countyAssessment11152 .. => .countyAssessment11152
  | .countyAssessment11154 .. => .countyAssessment11154
  | .countyAssessment11161 .. => .countyAssessment11161
  | .countyAssessment11162 .. => .countyAssessment11162
  | .countyAssessment11163 .. => .countyAssessment11163
  | .countyAssessment11164 .. => .countyAssessment11164
  | .countyAssessment11165 .. => .countyAssessment11165
  | .countyAssessment11166 .. => .countyAssessment11166
  | .countyAssessment11167 .. => .countyAssessment11167
  | .countyAssessment11152_5 .. => .countyAssessment11152_5
  | .countyAssessment11163_2 .. => .countyAssessment11163_2

theorem localVehicleAssessments_every_paragraph (x : LocalVehicleAssessmentsQuestion) :
    coveredRows (localVehicleAssessmentsPlan x) (localVehicleAssessmentsCode x).words ∧
    consequence ⟨localVehicleAssessmentsCode x,some true,.localVehicleAssessments x⟩ = .effect (.localVehicleAssessments (decidePlan (localVehicleAssessmentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def realtyDocumentTaxCode : RealtyDocumentTaxQuestion → Code
  | .reportedRealty11911 .. => .reportedRealty11911
  | .reportedRealty11923 .. => .reportedRealty11923
  | .reportedRealty11924 .. => .reportedRealty11924
  | .reportedRealty11925 .. => .reportedRealty11925
  | .reportedRealty11927 .. => .reportedRealty11927
  | .reportedRealty11931 .. => .reportedRealty11931
  | .reportedRealty11935 .. => .reportedRealty11935
  | .reportedRealty11930_5 .. => .reportedRealty11930_5

theorem realtyDocumentTax_every_paragraph (x : RealtyDocumentTaxQuestion) :
    coveredRows (realtyDocumentTaxPlan x) (realtyDocumentTaxCode x).words ∧
    consequence ⟨realtyDocumentTaxCode x,some true,.realtyDocumentTax x⟩ = .effect (.realtyDocumentTax (decidePlan (realtyDocumentTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def beverageExcisesCode : BeverageExcisesQuestion → Code
  | .beerWine32010 .. => .beerWine32010
  | .beerWine32151 .. => .beerWine32151
  | .beerWine32171 .. => .beerWine32171
  | .beerWine32176 .. => .beerWine32176
  | .beerWine32201 .. => .beerWine32201
  | .beerWine32211 .. => .beerWine32211
  | .beerWine32212 .. => .beerWine32212
  | .beerWine32220 .. => .beerWine32220
  | .beerWine32407 .. => .beerWine32407
  | .beerWine32452 .. => .beerWine32452
  | .beerWine32457_1 .. => .beerWine32457_1
  | .beerWine32457_2 .. => .beerWine32457_2
  | .beerWine32177_5 .. => .beerWine32177_5

theorem beverageExcises_every_paragraph (x : BeverageExcisesQuestion) :
    coveredRows (beverageExcisesPlan x) (beverageExcisesCode x).words ∧
    consequence ⟨beverageExcisesCode x,some true,.beverageExcises x⟩ = .effect (.beverageExcises (decidePlan (beverageExcisesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def earmarkedStateExcisesCode : EarmarkedStateExcisesQuestion → Code
  | .businessExcise31202 .. => .businessExcise31202
  | .businessExcise35001 .. => .businessExcise35001
  | .businessExcise35003 .. => .businessExcise35003
  | .businessExcise36001 .. => .businessExcise36001
  | .businessExcise36005 .. => .businessExcise36005
  | .businessExcise36021 .. => .businessExcise36021
  | .businessExcise36031 .. => .businessExcise36031
  | .businessExcise36034 .. => .businessExcise36034
  | .businessExcise36038 .. => .businessExcise36038
  | .businessExcise36039 .. => .businessExcise36039

theorem earmarkedStateExcises_every_paragraph (x : EarmarkedStateExcisesQuestion) :
    coveredRows (earmarkedStateExcisesPlan x) (earmarkedStateExcisesCode x).words ∧
    consequence ⟨earmarkedStateExcisesCode x,some true,.earmarkedStateExcises x⟩ = .effect (.earmarkedStateExcises (decidePlan (earmarkedStateExcisesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailTransitionTaxCode : RetailTransitionTaxQuestion → Code
  | .commercialSchedule34010 .. => .commercialSchedule34010
  | .commercialSchedule34011A .. => .commercialSchedule34011A
  | .commercialSchedule34011B .. => .commercialSchedule34011B
  | .commercialSchedule34011_01 .. => .commercialSchedule34011_01
  | .commercialSchedule34011_1 .. => .commercialSchedule34011_1
  | .commercialSchedule34011_2 .. => .commercialSchedule34011_2
  | .commercialSchedule34012A .. => .commercialSchedule34012A
  | .commercialSchedule34012B .. => .commercialSchedule34012B
  | .commercialSchedule34012_1 .. => .commercialSchedule34012_1
  | .commercialSchedule34012_2 .. => .commercialSchedule34012_2
  | .commercialSchedule34012_3 .. => .commercialSchedule34012_3
  | .commercialSchedule34012_5 .. => .commercialSchedule34012_5

theorem retailTransitionTax_every_paragraph (x : RetailTransitionTaxQuestion) :
    coveredRows (retailTransitionTaxPlan x) (retailTransitionTaxCode x).words ∧
    consequence ⟨retailTransitionTaxCode x,some true,.retailTransitionTax x⟩ = .effect (.retailTransitionTax (decidePlan (retailTransitionTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .vehicleDue10752 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10752 licensedVehicleExample)
  | .vehicleDue10753 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10753 licensedVehicleExample)
  | .vehicleDue10757 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10757 licensedVehicleExample)
  | .vehicleDue10758 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10758 licensedVehicleExample)
  | .vehicleDue10759 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10759 licensedVehicleExample)
  | .vehicleDue10760 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10760 licensedVehicleExample)
  | .vehicleDue10782 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10782 licensedVehicleExample)
  | .vehicleDue10784 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10784 licensedVehicleExample)
  | .vehicleDue10785 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10785 licensedVehicleExample)
  | .vehicleDue10788 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10788 licensedVehicleExample)
  | .vehicleDue10789 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10789 licensedVehicleExample)
  | .vehicleDue11050 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue11050 licensedVehicleExample)
  | .vehicleDue11051 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue11051 licensedVehicleExample)
  | .vehicleDue11052 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue11052 licensedVehicleExample)
  | .vehicleDue10783A => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10783A (purpleLicense false false))
  | .vehicleDue10783B => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10783B (purpleLicense true false))
  | .vehicleDue10783_2A => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10783_2A (purpleLicense false true))
  | .vehicleDue10783_2B => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10783_2B (purpleLicense true true))
  | .vehicleDue10752_1 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10752_1 licensedVehicleExample)
  | .vehicleDue10752_2 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10752_2 licensedVehicleExample)
  | .vehicleDue10752_5 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10752_5 licensedVehicleExample)
  | .vehicleDue10753_2 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10753_2 licensedVehicleExample)
  | .vehicleDue10753_3 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10753_3 licensedVehicleExample)
  | .vehicleDue10753_4 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10753_4 licensedVehicleExample)
  | .vehicleDue10753_6 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10753_6 licensedVehicleExample)
  | .vehicleDue10753_7 => interpretationOf library annualVehicleLicensesCode annualVehicleLicensesPlan
      .annualVehicleLicenses .annualVehicleLicenses annualVehicleLicenses_every_paragraph (.vehicleDue10753_7 licensedVehicleExample)
  | .vehicleCollect10770 => interpretationOf library vehiclePaymentsCode vehiclePaymentsPlan
      .vehiclePayments .vehiclePayments vehiclePayments_every_paragraph (.vehicleCollect10770 (vehicleTheft 60))
  | .vehicleCollect10851 => interpretationOf library vehiclePaymentsCode vehiclePaymentsPlan
      .vehiclePayments .vehiclePayments vehiclePayments_every_paragraph (.vehicleCollect10851 (vehicleTheft 60))
  | .vehicleCollect10856 => interpretationOf library vehiclePaymentsCode vehiclePaymentsPlan
      .vehiclePayments .vehiclePayments vehiclePayments_every_paragraph (.vehicleCollect10856 (vehicleTheft 60))
  | .vehicleCollect10858 => interpretationOf library vehiclePaymentsCode vehiclePaymentsPlan
      .vehiclePayments .vehiclePayments vehiclePayments_every_paragraph (.vehicleCollect10858 (vehicleTheft 60))
  | .vehicleCollect10879 => interpretationOf library vehiclePaymentsCode vehiclePaymentsPlan
      .vehiclePayments .vehiclePayments vehiclePayments_every_paragraph (.vehicleCollect10879 (vehicleTheft 60))
  | .vehicleCollect10902 => interpretationOf library vehiclePaymentsCode vehiclePaymentsPlan
      .vehiclePayments .vehiclePayments vehiclePayments_every_paragraph (.vehicleCollect10902 (vehicleTheft 60))
  | .motorRevenue11001 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11001 (monthlyLicenseDeposit 2011))
  | .motorRevenue11003 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11003 (monthlyLicenseDeposit 2011))
  | .motorRevenue11004 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11004 (monthlyLicenseDeposit 2011))
  | .motorRevenue11005 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11005 (monthlyLicenseDeposit 2011))
  | .motorRevenue11006 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11006 (monthlyLicenseDeposit 2011))
  | .motorRevenue11053 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11053 (monthlyLicenseDeposit 2011))
  | .motorRevenue10754_11 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue10754_11 (monthlyLicenseDeposit 2011))
  | .motorRevenue11001_5 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11001_5 (monthlyLicenseDeposit 2011))
  | .motorRevenue11004_5 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11004_5 (monthlyLicenseDeposit 2011))
  | .motorRevenue11005_1 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11005_1 (monthlyLicenseDeposit 2011))
  | .motorRevenue11005_3 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11005_3 (monthlyLicenseDeposit 2011))
  | .motorRevenue11005_4 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11005_4 (monthlyLicenseDeposit 2011))
  | .motorRevenue11005_6 => interpretationOf library motorFeeDistributionsCode motorFeeDistributionsPlan
      .motorFeeDistributions .motorFeeDistributions motorFeeDistributions_every_paragraph (.motorRevenue11005_6 (monthlyLicenseDeposit 2011))
  | .railAssessment11203 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11203 (railRepairRoll true))
  | .railAssessment11271 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11271 (railRepairRoll true))
  | .railAssessment11273 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11273 (railRepairRoll true))
  | .railAssessment11292 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11292 (railRepairRoll true))
  | .railAssessment11294 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11294 (railRepairRoll true))
  | .railAssessment11316 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11316 (railRepairRoll true))
  | .railAssessment11317 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11317 (railRepairRoll true))
  | .railAssessment11338 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11338 (railRepairRoll true))
  | .railAssessment11339 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11339 (railRepairRoll true))
  | .railAssessment11340 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11340 (railRepairRoll true))
  | .railAssessment11341 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11341 (railRepairRoll true))
  | .railAssessment11403 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11403 (railRepairRoll true))
  | .railAssessment11407 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11407 (railRepairRoll true))
  | .railAssessment11533 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11533 (railRepairRoll true))
  | .railAssessment11597 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11597 (railRepairRoll true))
  | .railAssessment11655 => interpretationOf library railcarValuationCode railcarValuationPlan
      .railcarValuation .railcarValuation railcarValuation_every_paragraph (.railAssessment11655 (railRepairRoll true))
  | .countyAssessment11103 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11103 (fareFreeze false))
  | .countyAssessment11106 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11106 (fareFreeze false))
  | .countyAssessment11151 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11151 (fareFreeze false))
  | .countyAssessment11152 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11152 (fareFreeze false))
  | .countyAssessment11154 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11154 (fareFreeze false))
  | .countyAssessment11161 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11161 (fareFreeze false))
  | .countyAssessment11162 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11162 (fareFreeze false))
  | .countyAssessment11163 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11163 (fareFreeze false))
  | .countyAssessment11164 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11164 (fareFreeze false))
  | .countyAssessment11165 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11165 (fareFreeze false))
  | .countyAssessment11166 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11166 (fareFreeze false))
  | .countyAssessment11167 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11167 (fareFreeze false))
  | .countyAssessment11152_5 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11152_5 (fareFreeze false))
  | .countyAssessment11163_2 => interpretationOf library localVehicleAssessmentsCode localVehicleAssessmentsPlan
      .localVehicleAssessments .localVehicleAssessments localVehicleAssessments_every_paragraph (.countyAssessment11163_2 (fareFreeze false))
  | .reportedRealty11911 => interpretationOf library realtyDocumentTaxCode realtyDocumentTaxPlan
      .realtyDocumentTax .realtyDocumentTax realtyDocumentTax_every_paragraph (.reportedRealty11911 homeTransferTax)
  | .reportedRealty11923 => interpretationOf library realtyDocumentTaxCode realtyDocumentTaxPlan
      .realtyDocumentTax .realtyDocumentTax realtyDocumentTax_every_paragraph (.reportedRealty11923 homeTransferTax)
  | .reportedRealty11924 => interpretationOf library realtyDocumentTaxCode realtyDocumentTaxPlan
      .realtyDocumentTax .realtyDocumentTax realtyDocumentTax_every_paragraph (.reportedRealty11924 homeTransferTax)
  | .reportedRealty11925 => interpretationOf library realtyDocumentTaxCode realtyDocumentTaxPlan
      .realtyDocumentTax .realtyDocumentTax realtyDocumentTax_every_paragraph (.reportedRealty11925 homeTransferTax)
  | .reportedRealty11927 => interpretationOf library realtyDocumentTaxCode realtyDocumentTaxPlan
      .realtyDocumentTax .realtyDocumentTax realtyDocumentTax_every_paragraph (.reportedRealty11927 homeTransferTax)
  | .reportedRealty11931 => interpretationOf library realtyDocumentTaxCode realtyDocumentTaxPlan
      .realtyDocumentTax .realtyDocumentTax realtyDocumentTax_every_paragraph (.reportedRealty11931 homeTransferTax)
  | .reportedRealty11935 => interpretationOf library realtyDocumentTaxCode realtyDocumentTaxPlan
      .realtyDocumentTax .realtyDocumentTax realtyDocumentTax_every_paragraph (.reportedRealty11935 homeTransferTax)
  | .reportedRealty11930_5 => interpretationOf library realtyDocumentTaxCode realtyDocumentTaxPlan
      .realtyDocumentTax .realtyDocumentTax realtyDocumentTax_every_paragraph (.reportedRealty11930_5 homeTransferTax)
  | .beerWine32010 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32010 (liquidShipment 5000 false))
  | .beerWine32151 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32151 (liquidShipment 5000 false))
  | .beerWine32171 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32171 (liquidShipment 5000 false))
  | .beerWine32176 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32176 (liquidShipment 5000 false))
  | .beerWine32201 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32201 (liquidShipment 5000 false))
  | .beerWine32211 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32211 (liquidShipment 5000 false))
  | .beerWine32212 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32212 (liquidShipment 5000 false))
  | .beerWine32220 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32220 (liquidShipment 5000 false))
  | .beerWine32407 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32407 (liquidShipment 5000 false))
  | .beerWine32452 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32452 (liquidShipment 5000 false))
  | .beerWine32457_1 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32457_1 (liquidShipment 5000 false))
  | .beerWine32457_2 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32457_2 (liquidShipment 5000 false))
  | .beerWine32177_5 => interpretationOf library beverageExcisesCode beverageExcisesPlan
      .beverageExcises .beverageExcises beverageExcises_every_paragraph (.beerWine32177_5 (liquidShipment 5000 false))
  | .businessExcise31202 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise31202 (quarterFund 500000))
  | .businessExcise35001 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise35001 (quarterFund 500000))
  | .businessExcise35003 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise35003 (quarterFund 500000))
  | .businessExcise36001 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise36001 (quarterFund 500000))
  | .businessExcise36005 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise36005 (quarterFund 500000))
  | .businessExcise36021 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise36021 (quarterFund 500000))
  | .businessExcise36031 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise36031 (quarterFund 500000))
  | .businessExcise36034 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise36034 (quarterFund 500000))
  | .businessExcise36038 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise36038 (quarterFund 500000))
  | .businessExcise36039 => interpretationOf library earmarkedStateExcisesCode earmarkedStateExcisesPlan
      .earmarkedStateExcises .earmarkedStateExcises earmarkedStateExcises_every_paragraph (.businessExcise36039 (quarterFund 500000))
  | .commercialSchedule34010 => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34010 (quarterSale 7))
  | .commercialSchedule34011A => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34011A (quarterSale 7))
  | .commercialSchedule34011B => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34011B (quarterSale 7))
  | .commercialSchedule34011_01 => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34011_01 (quarterSale 7))
  | .commercialSchedule34011_1 => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34011_1 (quarterSale 7))
  | .commercialSchedule34011_2 => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34011_2 (quarterSale 7))
  | .commercialSchedule34012A => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34012A (quarterSale 7))
  | .commercialSchedule34012B => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34012B (quarterSale 7))
  | .commercialSchedule34012_1 => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34012_1 (quarterSale 7))
  | .commercialSchedule34012_2 => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34012_2 (quarterSale 7))
  | .commercialSchedule34012_3 => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34012_3 (quarterSale 7))
  | .commercialSchedule34012_5 => interpretationOf library retailTransitionTaxCode retailTransitionTaxPlan
      .retailTransitionTax .retailTransitionTax retailTransitionTax_every_paragraph (.commercialSchedule34012_5 (quarterSale 7))

def catalog : List Code := [
  .vehicleDue10752, .vehicleDue10753, .vehicleDue10757, .vehicleDue10758, .vehicleDue10759,
  .vehicleDue10760, .vehicleDue10782, .vehicleDue10784, .vehicleDue10785, .vehicleDue10788,
  .vehicleDue10789, .vehicleDue11050, .vehicleDue11051, .vehicleDue11052, .vehicleDue10783A,
  .vehicleDue10783B, .vehicleDue10783_2A, .vehicleDue10783_2B, .vehicleDue10752_1, .vehicleDue10752_2,
  .vehicleDue10752_5, .vehicleDue10753_2, .vehicleDue10753_3, .vehicleDue10753_4, .vehicleDue10753_6,
  .vehicleDue10753_7, .vehicleCollect10770, .vehicleCollect10851, .vehicleCollect10856, .vehicleCollect10858,
  .vehicleCollect10879, .vehicleCollect10902, .motorRevenue11001, .motorRevenue11003, .motorRevenue11004,
  .motorRevenue11005, .motorRevenue11006, .motorRevenue11053, .motorRevenue10754_11, .motorRevenue11001_5,
  .motorRevenue11004_5, .motorRevenue11005_1, .motorRevenue11005_3, .motorRevenue11005_4, .motorRevenue11005_6,
  .railAssessment11203, .railAssessment11271, .railAssessment11273, .railAssessment11292, .railAssessment11294,
  .railAssessment11316, .railAssessment11317, .railAssessment11338, .railAssessment11339, .railAssessment11340,
  .railAssessment11341, .railAssessment11403, .railAssessment11407, .railAssessment11533, .railAssessment11597,
  .railAssessment11655, .countyAssessment11103, .countyAssessment11106, .countyAssessment11151, .countyAssessment11152,
  .countyAssessment11154, .countyAssessment11161, .countyAssessment11162, .countyAssessment11163, .countyAssessment11164,
  .countyAssessment11165, .countyAssessment11166, .countyAssessment11167, .countyAssessment11152_5, .countyAssessment11163_2,
  .reportedRealty11911, .reportedRealty11923, .reportedRealty11924, .reportedRealty11925, .reportedRealty11927,
  .reportedRealty11931, .reportedRealty11935, .reportedRealty11930_5, .beerWine32010, .beerWine32151,
  .beerWine32171, .beerWine32176, .beerWine32201, .beerWine32211, .beerWine32212,
  .beerWine32220, .beerWine32407, .beerWine32452, .beerWine32457_1, .beerWine32457_2,
  .beerWine32177_5, .businessExcise31202, .businessExcise35001, .businessExcise35003, .businessExcise36001,
  .businessExcise36005, .businessExcise36021, .businessExcise36031, .businessExcise36034, .businessExcise36038,
  .businessExcise36039, .commercialSchedule34010, .commercialSchedule34011A, .commercialSchedule34011B, .commercialSchedule34011_01,
  .commercialSchedule34011_1, .commercialSchedule34011_2, .commercialSchedule34012A, .commercialSchedule34012B, .commercialSchedule34012_1,
  .commercialSchedule34012_2, .commercialSchedule34012_3, .commercialSchedule34012_5]
end TaxLaw.BusinessCreditsAnnualVehicleLicensesLaw

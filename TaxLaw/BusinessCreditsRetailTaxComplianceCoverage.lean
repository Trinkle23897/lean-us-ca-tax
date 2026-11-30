import TaxLaw.BusinessCreditsRetailTaxComplianceRules
namespace TaxLaw.BusinessCreditsRetailTaxComplianceLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def retailTaxComplianceCode : RetailTaxComplianceQuestion → Code
  | .retailInspection34013 .. => .retailInspection34013
  | .retailInspection34014 .. => .retailInspection34014
  | .retailInspection34015 .. => .retailInspection34015
  | .retailInspection34016 .. => .retailInspection34016
  | .retailInspection34013_1 .. => .retailInspection34013_1
  | .retailInspection34014_1 .. => .retailInspection34014_1
  | .retailInspection34015_1 .. => .retailInspection34015_1
  | .retailInspection34015_2 .. => .retailInspection34015_2
  | .retailInspection34015_3 .. => .retailInspection34015_3
  | .retailInspection34021_5 .. => .retailInspection34021_5

theorem retailTaxCompliance_every_paragraph (x : RetailTaxComplianceQuestion) :
    coveredRows (retailTaxCompliancePlan x) (retailTaxComplianceCode x).words ∧
    consequence ⟨retailTaxComplianceCode x,some true,.retailTaxCompliance x⟩ = .effect (.retailTaxCompliance (decidePlan (retailTaxCompliancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailFinanceCode : RetailFinanceQuestion → Code
  | .regulatedBudget34018 .. => .regulatedBudget34018
  | .regulatedBudget34019 .. => .regulatedBudget34019
  | .regulatedBudget34019_01 .. => .regulatedBudget34019_01
  | .regulatedBudget34019_1 .. => .regulatedBudget34019_1
  | .regulatedBudget34020_1 .. => .regulatedBudget34020_1

theorem retailFinance_every_paragraph (x : RetailFinanceQuestion) :
    coveredRows (retailFinancePlan x) (retailFinanceCode x).words ∧
    consequence ⟨retailFinanceCode x,some true,.retailFinance x⟩ = .effect (.retailFinance (decidePlan (retailFinancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def timberPowerCode : TimberPowerQuestion → Code
  | .timberPower38104 .. => .timberPower38104
  | .timberPower38108 .. => .timberPower38108
  | .timberPower38109 .. => .timberPower38109
  | .timberPower38116 .. => .timberPower38116
  | .timberPower38202 .. => .timberPower38202
  | .timberPower38204 .. => .timberPower38204
  | .timberPower38574 .. => .timberPower38574
  | .timberPower38903 .. => .timberPower38903
  | .timberPower38904 .. => .timberPower38904
  | .timberPower40010 .. => .timberPower40010
  | .timberPower40016 .. => .timberPower40016
  | .timberPower40023 .. => .timberPower40023
  | .timberPower40061 .. => .timberPower40061
  | .timberPower40182 .. => .timberPower40182
  | .timberPower40208 .. => .timberPower40208
  | .timberPower38101_5 .. => .timberPower38101_5
  | .timberPower38905_1 .. => .timberPower38905_1

theorem timberPower_every_paragraph (x : TimberPowerQuestion) :
    coveredRows (timberPowerPlan x) (timberPowerCode x).words ∧
    consequence ⟨timberPowerCode x,some true,.timberPower x⟩ = .effect (.timberPower (decidePlan (timberPowerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mineralRemittancesCode : MineralRemittancesQuestion → Code
  | .resourceFees46011 .. => .resourceFees46011
  | .resourceFees46012 .. => .resourceFees46012
  | .resourceFees46024 .. => .resourceFees46024
  | .resourceFees46054 .. => .resourceFees46054
  | .resourceFees46101 .. => .resourceFees46101
  | .resourceFees46151 .. => .resourceFees46151
  | .resourceFees46653 .. => .resourceFees46653
  | .resourceFees47000 .. => .resourceFees47000
  | .resourceFees47002 .. => .resourceFees47002
  | .resourceFees47010 .. => .resourceFees47010
  | .resourceFees47020 .. => .resourceFees47020
  | .resourceFees47070 .. => .resourceFees47070
  | .resourceFees47080 .. => .resourceFees47080
  | .resourceFees47090 .. => .resourceFees47090
  | .resourceFees47100 .. => .resourceFees47100
  | .resourceFees47115 .. => .resourceFees47115
  | .resourceFees50108 .. => .resourceFees50108
  | .resourceFees46001_5 .. => .resourceFees46001_5

theorem mineralRemittances_every_paragraph (x : MineralRemittancesQuestion) :
    coveredRows (mineralRemittancesPlan x) (mineralRemittancesCode x).words ∧
    consequence ⟨mineralRemittancesCode x,some true,.mineralRemittances x⟩ = .effect (.mineralRemittances (decidePlan (mineralRemittancesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def wasteReturnsCode : WasteReturnsQuestion → Code
  | .wasteAccounts43152 .. => .wasteAccounts43152
  | .wasteAccounts43804 .. => .wasteAccounts43804
  | .wasteAccounts43806 .. => .wasteAccounts43806
  | .wasteAccounts43807 .. => .wasteAccounts43807
  | .wasteAccounts45151 .. => .wasteAccounts45151
  | .wasteAccounts45901 .. => .wasteAccounts45901
  | .wasteAccounts45981 .. => .wasteAccounts45981
  | .wasteAccounts53001 .. => .wasteAccounts53001
  | .wasteAccounts53002 .. => .wasteAccounts53002
  | .wasteAccounts53004 .. => .wasteAccounts53004
  | .wasteAccounts53005 .. => .wasteAccounts53005
  | .wasteAccounts53006 .. => .wasteAccounts53006
  | .wasteAccounts55191 .. => .wasteAccounts55191
  | .wasteAccounts43002_3 .. => .wasteAccounts43002_3
  | .wasteAccounts43152_13 .. => .wasteAccounts43152_13
  | .wasteAccounts43152_6 .. => .wasteAccounts43152_6
  | .wasteAccounts43152_8 .. => .wasteAccounts43152_8
  | .wasteAccounts43152_9 .. => .wasteAccounts43152_9
  | .wasteAccounts43507_5 .. => .wasteAccounts43507_5
  | .wasteAccounts55363_5 .. => .wasteAccounts55363_5

theorem wasteReturns_every_paragraph (x : WasteReturnsQuestion) :
    coveredRows (wasteReturnsPlan x) (wasteReturnsCode x).words ∧
    consequence ⟨wasteReturnsCode x,some true,.wasteReturns x⟩ = .effect (.wasteReturns (decidePlan (wasteReturnsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def phoneSubscriberCode : PhoneSubscriberQuestion → Code
  | .phoneLines41003 .. => .phoneLines41003
  | .phoneLines41007 .. => .phoneLines41007
  | .phoneLines41009 .. => .phoneLines41009
  | .phoneLines41020 .. => .phoneLines41020
  | .phoneLines41021 .. => .phoneLines41021
  | .phoneLines41022 .. => .phoneLines41022
  | .phoneLines41023 .. => .phoneLines41023
  | .phoneLines41046 .. => .phoneLines41046
  | .phoneLines41050 .. => .phoneLines41050
  | .phoneLines41052 .. => .phoneLines41052
  | .phoneLines41150 .. => .phoneLines41150
  | .phoneLines41152 .. => .phoneLines41152
  | .phoneLines41007_1 .. => .phoneLines41007_1
  | .phoneLines41007_2 .. => .phoneLines41007_2
  | .phoneLines41007_3 .. => .phoneLines41007_3
  | .phoneLines41016_5 .. => .phoneLines41016_5
  | .phoneLines41019_5 .. => .phoneLines41019_5

theorem phoneSubscriber_every_paragraph (x : PhoneSubscriberQuestion) :
    coveredRows (phoneSubscriberPlan x) (phoneSubscriberCode x).words ∧
    consequence ⟨phoneSubscriberCode x,some true,.phoneSubscriber x⟩ = .effect (.phoneSubscriber (decidePlan (phoneSubscriberPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def phonePlanningCode : PhonePlanningQuestion → Code
  | .fund91141030 .. => .fund91141030
  | .fund91141031 .. => .fund91141031
  | .fund91141135 .. => .fund91141135
  | .fund91141136 .. => .fund91141136
  | .fund91141137 .. => .fund91141137
  | .fund91141138 .. => .fund91141138
  | .fund91141140 .. => .fund91141140

theorem phonePlanning_every_paragraph (x : PhonePlanningQuestion) :
    coveredRows (phonePlanningPlan x) (phonePlanningCode x).words ∧
    consequence ⟨phonePlanningCode x,some true,.phonePlanning x⟩ = .effect (.phonePlanning (decidePlan (phonePlanningPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mobileSalesCode : MobileSalesQuestion → Code
  | .prepaidPhone41028 .. => .prepaidPhone41028
  | .prepaidPhone42100 .. => .prepaidPhone42100
  | .prepaidPhone42101 .. => .prepaidPhone42101
  | .prepaidPhone41007_5 .. => .prepaidPhone41007_5
  | .prepaidPhone41053_1 .. => .prepaidPhone41053_1
  | .prepaidPhone42101_7 .. => .prepaidPhone42101_7
  | .prepaidPhone42101_8 .. => .prepaidPhone42101_8
  | .prepaidPhone42101_9 .. => .prepaidPhone42101_9
  | .prepaidPhone42103_1 .. => .prepaidPhone42103_1

theorem mobileSales_every_paragraph (x : MobileSalesQuestion) :
    coveredRows (mobileSalesPlan x) (mobileSalesCode x).words ∧
    consequence ⟨mobileSalesCode x,some true,.mobileSales x⟩ = .effect (.mobileSales (decidePlan (mobileSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mobileOrdinancesCode : MobileOrdinancesQuestion → Code
  | .districtPhone42102 .. => .districtPhone42102
  | .districtPhone42103 .. => .districtPhone42103
  | .districtPhone42104 .. => .districtPhone42104
  | .districtPhone42105 .. => .districtPhone42105
  | .districtPhone42101_5 .. => .districtPhone42101_5
  | .districtPhone42101_6 .. => .districtPhone42101_6
  | .districtPhone42102_5 .. => .districtPhone42102_5

theorem mobileOrdinances_every_paragraph (x : MobileOrdinancesQuestion) :
    coveredRows (mobileOrdinancesPlan x) (mobileOrdinancesCode x).words ∧
    consequence ⟨mobileOrdinancesCode x,some true,.mobileOrdinances x⟩ = .effect (.mobileOrdinances (decidePlan (mobileOrdinancesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .retailInspection34013 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34013 (retailerOfficerNotice true))
  | .retailInspection34014 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34014 (retailerOfficerNotice true))
  | .retailInspection34015 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34015 (retailerOfficerNotice true))
  | .retailInspection34016 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34016 (retailerOfficerNotice true))
  | .retailInspection34013_1 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34013_1 (retailerOfficerNotice true))
  | .retailInspection34014_1 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34014_1 (retailerOfficerNotice true))
  | .retailInspection34015_1 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34015_1 (retailerOfficerNotice true))
  | .retailInspection34015_2 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34015_2 (retailerOfficerNotice true))
  | .retailInspection34015_3 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34015_3 (retailerOfficerNotice true))
  | .retailInspection34021_5 => interpretationOf library retailTaxComplianceCode retailTaxCompliancePlan
      .retailTaxCompliance .retailTaxCompliance retailTaxCompliance_every_paragraph (.retailInspection34021_5 (retailerOfficerNotice true))
  | .regulatedBudget34018 => interpretationOf library retailFinanceCode retailFinancePlan
      .retailFinance .retailFinance retailFinance_every_paragraph (.regulatedBudget34018 (retailFundYear 2024))
  | .regulatedBudget34019 => interpretationOf library retailFinanceCode retailFinancePlan
      .retailFinance .retailFinance retailFinance_every_paragraph (.regulatedBudget34019 (retailFundYear 2024))
  | .regulatedBudget34019_01 => interpretationOf library retailFinanceCode retailFinancePlan
      .retailFinance .retailFinance retailFinance_every_paragraph (.regulatedBudget34019_01 (retailFundYear 2023))
  | .regulatedBudget34019_1 => interpretationOf library retailFinanceCode retailFinancePlan
      .retailFinance .retailFinance retailFinance_every_paragraph (.regulatedBudget34019_1 (retailFundYear 2023))
  | .regulatedBudget34020_1 => interpretationOf library retailFinanceCode retailFinancePlan
      .retailFinance .retailFinance retailFinance_every_paragraph (.regulatedBudget34020_1 (retailFundYear 2024))
  | .timberPower38104 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38104 (mixedForest 1))
  | .timberPower38108 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38108 (mixedForest 1))
  | .timberPower38109 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38109 (mixedForest 1))
  | .timberPower38116 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38116 (mixedForest 1))
  | .timberPower38202 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38202 (mixedForest 1))
  | .timberPower38204 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38204 (mixedForest 1))
  | .timberPower38574 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38574 (mixedForest 1))
  | .timberPower38903 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38903 (mixedForest 1))
  | .timberPower38904 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38904 (mixedForest 1))
  | .timberPower40010 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower40010 (mixedForest 1))
  | .timberPower40016 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower40016 (mixedForest 1))
  | .timberPower40023 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower40023 (mixedForest 1))
  | .timberPower40061 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower40061 (mixedForest 1))
  | .timberPower40182 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower40182 (mixedForest 1))
  | .timberPower40208 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower40208 (mixedForest 1))
  | .timberPower38101_5 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38101_5 (mixedForest 1))
  | .timberPower38905_1 => interpretationOf library timberPowerCode timberPowerPlan
      .timberPower .timberPower timberPower_every_paragraph (.timberPower38905_1 (mixedForest 1))
  | .resourceFees46011 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees46011 (mineralQuarter false))
  | .resourceFees46012 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees46012 (mineralQuarter false))
  | .resourceFees46024 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees46024 (mineralQuarter false))
  | .resourceFees46054 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees46054 (mineralQuarter false))
  | .resourceFees46101 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees46101 (mineralQuarter false))
  | .resourceFees46151 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees46151 (mineralQuarter false))
  | .resourceFees46653 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees46653 (mineralQuarter false))
  | .resourceFees47000 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47000 (mineralQuarter false))
  | .resourceFees47002 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47002 (mineralQuarter false))
  | .resourceFees47010 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47010 (mineralQuarter false))
  | .resourceFees47020 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47020 (mineralQuarter false))
  | .resourceFees47070 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47070 (mineralQuarter false))
  | .resourceFees47080 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47080 (mineralQuarter false))
  | .resourceFees47090 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47090 (mineralQuarter false))
  | .resourceFees47100 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47100 (mineralQuarter false))
  | .resourceFees47115 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees47115 (mineralQuarter false))
  | .resourceFees50108 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees50108 (mineralQuarter false))
  | .resourceFees46001_5 => interpretationOf library mineralRemittancesCode mineralRemittancesPlan
      .mineralRemittances .mineralRemittances mineralRemittances_every_paragraph (.resourceFees46001_5 (mineralQuarter false))
  | .wasteAccounts43152 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43152 (wasteFeePeriod 2025))
  | .wasteAccounts43804 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43804 (wasteFeePeriod 2025))
  | .wasteAccounts43806 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43806 (wasteFeePeriod 2025))
  | .wasteAccounts43807 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43807 (wasteFeePeriod 2025))
  | .wasteAccounts45151 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts45151 (wasteFeePeriod 2025))
  | .wasteAccounts45901 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts45901 (wasteFeePeriod 2025))
  | .wasteAccounts45981 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts45981 (wasteFeePeriod 2025))
  | .wasteAccounts53001 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts53001 (wasteFeePeriod 2025))
  | .wasteAccounts53002 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts53002 (wasteFeePeriod 2025))
  | .wasteAccounts53004 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts53004 (wasteFeePeriod 2025))
  | .wasteAccounts53005 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts53005 (wasteFeePeriod 2025))
  | .wasteAccounts53006 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts53006 (wasteFeePeriod 2025))
  | .wasteAccounts55191 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts55191 (wasteFeePeriod 2025))
  | .wasteAccounts43002_3 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43002_3 (wasteFeePeriod 2025))
  | .wasteAccounts43152_13 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43152_13 (wasteFeePeriod 2025))
  | .wasteAccounts43152_6 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43152_6 (wasteFeePeriod 2025))
  | .wasteAccounts43152_8 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43152_8 (wasteFeePeriod 2025))
  | .wasteAccounts43152_9 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43152_9 (wasteFeePeriod 2025))
  | .wasteAccounts43507_5 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts43507_5 (wasteFeePeriod 2025))
  | .wasteAccounts55363_5 => interpretationOf library wasteReturnsCode wasteReturnsPlan
      .wasteReturns .wasteReturns wasteReturns_every_paragraph (.wasteAccounts55363_5 (wasteFeePeriod 2025))
  | .phoneLines41003 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41003 (chargingLines 2))
  | .phoneLines41007 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41007 (chargingLines 2))
  | .phoneLines41009 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41009 (chargingLines 2))
  | .phoneLines41020 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41020 (chargingLines 2))
  | .phoneLines41021 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41021 (chargingLines 2))
  | .phoneLines41022 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41022 (chargingLines 2))
  | .phoneLines41023 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41023 (chargingLines 2))
  | .phoneLines41046 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41046 (chargingLines 2))
  | .phoneLines41050 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41050 (chargingLines 2))
  | .phoneLines41052 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41052 (chargingLines 2))
  | .phoneLines41150 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41150 (chargingLines 2))
  | .phoneLines41152 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41152 (chargingLines 2))
  | .phoneLines41007_1 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41007_1 (chargingLines 2))
  | .phoneLines41007_2 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41007_2 (chargingLines 2))
  | .phoneLines41007_3 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41007_3 (chargingLines 2))
  | .phoneLines41016_5 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41016_5 (chargingLines 2))
  | .phoneLines41019_5 => interpretationOf library phoneSubscriberCode phoneSubscriberPlan
      .phoneSubscriber .phoneSubscriber phoneSubscriber_every_paragraph (.phoneLines41019_5 (chargingLines 2))
  | .fund91141030 => interpretationOf library phonePlanningCode phonePlanningPlan
      .phonePlanning .phonePlanning phonePlanning_every_paragraph (.fund91141030 (systemGrant 5000))
  | .fund91141031 => interpretationOf library phonePlanningCode phonePlanningPlan
      .phonePlanning .phonePlanning phonePlanning_every_paragraph (.fund91141031 (systemGrant 5000))
  | .fund91141135 => interpretationOf library phonePlanningCode phonePlanningPlan
      .phonePlanning .phonePlanning phonePlanning_every_paragraph (.fund91141135 (systemGrant 5000))
  | .fund91141136 => interpretationOf library phonePlanningCode phonePlanningPlan
      .phonePlanning .phonePlanning phonePlanning_every_paragraph (.fund91141136 (systemGrant 5000))
  | .fund91141137 => interpretationOf library phonePlanningCode phonePlanningPlan
      .phonePlanning .phonePlanning phonePlanning_every_paragraph (.fund91141137 (systemGrant 5000))
  | .fund91141138 => interpretationOf library phonePlanningCode phonePlanningPlan
      .phonePlanning .phonePlanning phonePlanning_every_paragraph (.fund91141138 (systemGrant 5000))
  | .fund91141140 => interpretationOf library phonePlanningCode phonePlanningPlan
      .phonePlanning .phonePlanning phonePlanning_every_paragraph (.fund91141140 (systemGrant 5000))
  | .prepaidPhone41028 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone41028 (wirelessCounter 500000))
  | .prepaidPhone42100 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone42100 (wirelessCounter 500000))
  | .prepaidPhone42101 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone42101 (wirelessCounter 500000))
  | .prepaidPhone41007_5 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone41007_5 (wirelessCounter 500000))
  | .prepaidPhone41053_1 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone41053_1 (wirelessCounter 500000))
  | .prepaidPhone42101_7 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone42101_7 (wirelessCounter 500000))
  | .prepaidPhone42101_8 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone42101_8 (wirelessCounter 500000))
  | .prepaidPhone42101_9 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone42101_9 (wirelessCounter 500000))
  | .prepaidPhone42103_1 => interpretationOf library mobileSalesCode mobileSalesPlan
      .mobileSales .mobileSales mobileSales_every_paragraph (.prepaidPhone42103_1 (wirelessCounter 500000))
  | .districtPhone42102 => interpretationOf library mobileOrdinancesCode mobileOrdinancesPlan
      .mobileOrdinances .mobileOrdinances mobileOrdinances_every_paragraph (.districtPhone42102 (localHandset 149))
  | .districtPhone42103 => interpretationOf library mobileOrdinancesCode mobileOrdinancesPlan
      .mobileOrdinances .mobileOrdinances mobileOrdinances_every_paragraph (.districtPhone42103 (localHandset 149))
  | .districtPhone42104 => interpretationOf library mobileOrdinancesCode mobileOrdinancesPlan
      .mobileOrdinances .mobileOrdinances mobileOrdinances_every_paragraph (.districtPhone42104 (localHandset 149))
  | .districtPhone42105 => interpretationOf library mobileOrdinancesCode mobileOrdinancesPlan
      .mobileOrdinances .mobileOrdinances mobileOrdinances_every_paragraph (.districtPhone42105 (localHandset 149))
  | .districtPhone42101_5 => interpretationOf library mobileOrdinancesCode mobileOrdinancesPlan
      .mobileOrdinances .mobileOrdinances mobileOrdinances_every_paragraph (.districtPhone42101_5 (localHandset 149))
  | .districtPhone42101_6 => interpretationOf library mobileOrdinancesCode mobileOrdinancesPlan
      .mobileOrdinances .mobileOrdinances mobileOrdinances_every_paragraph (.districtPhone42101_6 (localHandset 149))
  | .districtPhone42102_5 => interpretationOf library mobileOrdinancesCode mobileOrdinancesPlan
      .mobileOrdinances .mobileOrdinances mobileOrdinances_every_paragraph (.districtPhone42102_5 (localHandset 149))

def catalog : List Code := [
  .retailInspection34013, .retailInspection34014, .retailInspection34015, .retailInspection34016, .retailInspection34013_1,
  .retailInspection34014_1, .retailInspection34015_1, .retailInspection34015_2, .retailInspection34015_3, .retailInspection34021_5,
  .regulatedBudget34018, .regulatedBudget34019, .regulatedBudget34019_01, .regulatedBudget34019_1, .regulatedBudget34020_1,
  .timberPower38104, .timberPower38108, .timberPower38109, .timberPower38116, .timberPower38202,
  .timberPower38204, .timberPower38574, .timberPower38903, .timberPower38904, .timberPower40010,
  .timberPower40016, .timberPower40023, .timberPower40061, .timberPower40182, .timberPower40208,
  .timberPower38101_5, .timberPower38905_1, .resourceFees46011, .resourceFees46012, .resourceFees46024,
  .resourceFees46054, .resourceFees46101, .resourceFees46151, .resourceFees46653, .resourceFees47000,
  .resourceFees47002, .resourceFees47010, .resourceFees47020, .resourceFees47070, .resourceFees47080,
  .resourceFees47090, .resourceFees47100, .resourceFees47115, .resourceFees50108, .resourceFees46001_5,
  .wasteAccounts43152, .wasteAccounts43804, .wasteAccounts43806, .wasteAccounts43807, .wasteAccounts45151,
  .wasteAccounts45901, .wasteAccounts45981, .wasteAccounts53001, .wasteAccounts53002, .wasteAccounts53004,
  .wasteAccounts53005, .wasteAccounts53006, .wasteAccounts55191, .wasteAccounts43002_3, .wasteAccounts43152_13,
  .wasteAccounts43152_6, .wasteAccounts43152_8, .wasteAccounts43152_9, .wasteAccounts43507_5, .wasteAccounts55363_5,
  .phoneLines41003, .phoneLines41007, .phoneLines41009, .phoneLines41020, .phoneLines41021,
  .phoneLines41022, .phoneLines41023, .phoneLines41046, .phoneLines41050, .phoneLines41052,
  .phoneLines41150, .phoneLines41152, .phoneLines41007_1, .phoneLines41007_2, .phoneLines41007_3,
  .phoneLines41016_5, .phoneLines41019_5, .fund91141030, .fund91141031, .fund91141135,
  .fund91141136, .fund91141137, .fund91141138, .fund91141140, .prepaidPhone41028,
  .prepaidPhone42100, .prepaidPhone42101, .prepaidPhone41007_5, .prepaidPhone41053_1, .prepaidPhone42101_7,
  .prepaidPhone42101_8, .prepaidPhone42101_9, .prepaidPhone42103_1, .districtPhone42102, .districtPhone42103,
  .districtPhone42104, .districtPhone42105, .districtPhone42101_5, .districtPhone42101_6, .districtPhone42102_5]
end TaxLaw.BusinessCreditsRetailTaxComplianceLaw

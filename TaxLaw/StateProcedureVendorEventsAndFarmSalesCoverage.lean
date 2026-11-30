import TaxLaw.StateProcedureVendorEventsAndFarmSalesRules
namespace TaxLaw.StateProcedureVendorEventsAndFarmSalesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def vendorEventsAndFarmSalesCode : VendorEventsAndFarmSalesQuestion → Code
  | .ca6073 .. => .ca6073
  | .ca6073x2 .. => .ca6073x2
  | .ca6074 .. => .ca6074
  | .ca6075 .. => .ca6075
  | .ca6077 .. => .ca6077
  | .ca6358 .. => .ca6358
  | .ca6358x1 .. => .ca6358x1
  | .ca6358x5 .. => .ca6358x5

theorem vendorEventsAndFarmSales_every_paragraph (x : VendorEventsAndFarmSalesQuestion) :
    coveredRows (vendorEventsAndFarmSalesPlan x) (vendorEventsAndFarmSalesCode x).words ∧
    consequence ⟨vendorEventsAndFarmSalesCode x,some true,.vendorEventsAndFarmSales x⟩ = .effect (.vendorEventsAndFarmSales (decidePlan (vendorEventsAndFarmSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailStockAndImportCode : RetailStockAndImportQuestion → Code
  | .ca6094 .. => .ca6094
  | .ca6094x5 .. => .ca6094x5
  | .ca6243x1 .. => .ca6243x1
  | .ca6244 .. => .ca6244
  | .ca6247 .. => .ca6247
  | .ca6248 .. => .ca6248

theorem retailStockAndImport_every_paragraph (x : RetailStockAndImportQuestion) :
    coveredRows (retailStockAndImportPlan x) (retailStockAndImportCode x).words ∧
    consequence ⟨retailStockAndImportCode x,some true,.retailStockAndImport x⟩ = .effect (.retailStockAndImport (decidePlan (retailStockAndImportPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def chargedOffRetailTaxCode : ChargedOffRetailTaxQuestion → Code
  | .ca6055v2024349 .. => .ca6055v2024349
  | .ca6055v20243410 .. => .ca6055v20243410
  | .ca6203x5v20243411 .. => .ca6203x5v20243411
  | .ca6203x5v20243412 .. => .ca6203x5v20243412

theorem chargedOffRetailTax_every_paragraph (x : ChargedOffRetailTaxQuestion) :
    coveredRows (chargedOffRetailTaxPlan x) (chargedOffRetailTaxCode x).words ∧
    consequence ⟨chargedOffRetailTaxCode x,some true,.chargedOffRetailTax x⟩ = .effect (.chargedOffRetailTax (decidePlan (chargedOffRetailTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def homeSupportSalesApprovalCode : HomeSupportSalesApprovalQuestion → Code
  | .ca6150 .. => .ca6150
  | .ca6151 .. => .ca6151
  | .ca6170 .. => .ca6170

theorem homeSupportSalesApproval_every_paragraph (x : HomeSupportSalesApprovalQuestion) :
    coveredRows (homeSupportSalesApprovalPlan x) (homeSupportSalesApprovalCode x).words ∧
    consequence ⟨homeSupportSalesApprovalCode x,some true,.homeSupportSalesApproval x⟩ = .effect (.homeSupportSalesApproval (decidePlan (homeSupportSalesApprovalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def diningAndFoodGoodsCode : DiningAndFoodGoodsQuestion → Code
  | .ca6359 .. => .ca6359
  | .ca6363 .. => .ca6363
  | .ca6363x5 .. => .ca6363x5
  | .ca6363x6 .. => .ca6363x6
  | .ca6359x8 .. => .ca6359x8
  | .ca6364 .. => .ca6364
  | .ca6373 .. => .ca6373

theorem diningAndFoodGoods_every_paragraph (x : DiningAndFoodGoodsQuestion) :
    coveredRows (diningAndFoodGoodsPlan x) (diningAndFoodGoodsCode x).words ∧
    consequence ⟨diningAndFoodGoodsCode x,some true,.diningAndFoodGoods x⟩ = .effect (.diningAndFoodGoods (decidePlan (diningAndFoodGoodsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def volunteerAndMachineSalesCode : VolunteerAndMachineSalesQuestion → Code
  | .ca6361 .. => .ca6361
  | .ca6361x1 .. => .ca6361x1
  | .ca6370 .. => .ca6370
  | .ca6370x5 .. => .ca6370x5
  | .ca6359x2 .. => .ca6359x2
  | .ca6359x4 .. => .ca6359x4
  | .ca6359x45 .. => .ca6359x45
  | .ca6363x3 .. => .ca6363x3
  | .ca6363x4 .. => .ca6363x4
  | .ca6375x5 .. => .ca6375x5

theorem volunteerAndMachineSales_every_paragraph (x : VolunteerAndMachineSalesQuestion) :
    coveredRows (volunteerAndMachineSalesPlan x) (volunteerAndMachineSalesCode x).words ∧
    consequence ⟨volunteerAndMachineSalesCode x,some true,.volunteerAndMachineSales x⟩ = .effect (.volunteerAndMachineSales (decidePlan (volunteerAndMachineSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def collectionAndSchoolLoansCode : CollectionAndSchoolLoansQuestion → Code
  | .ca6365 .. => .ca6365
  | .ca6366x3 .. => .ca6366x3
  | .ca6366x4 .. => .ca6366x4
  | .ca6404 .. => .ca6404

theorem collectionAndSchoolLoans_every_paragraph (x : CollectionAndSchoolLoansQuestion) :
    coveredRows (collectionAndSchoolLoansPlan x) (collectionAndSchoolLoansCode x).words ∧
    consequence ⟨collectionAndSchoolLoansCode x,some true,.collectionAndSchoolLoans x⟩ = .effect (.collectionAndSchoolLoans (decidePlan (collectionAndSchoolLoansPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailMediaRightsCode : RetailMediaRightsQuestion → Code
  | .ca6362x4 .. => .ca6362x4
  | .ca6362x5 .. => .ca6362x5
  | .ca6362x7 .. => .ca6362x7
  | .ca6362x8 .. => .ca6362x8
  | .ca6372 .. => .ca6372
  | .ca6372x1 .. => .ca6372x1
  | .ca6379x8 .. => .ca6379x8
  | .ca6406v196924 .. => .ca6406v196924
  | .ca6406v20262318 .. => .ca6406v20262318

theorem retailMediaRights_every_paragraph (x : RetailMediaRightsQuestion) :
    coveredRows (retailMediaRightsPlan x) (retailMediaRightsCode x).words ∧
    consequence ⟨retailMediaRightsCode x,some true,.retailMediaRights x⟩ = .effect (.retailMediaRights (decidePlan (retailMediaRightsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def healthAndCareSalesCode : HealthAndCareSalesQuestion → Code
  | .ca6363x10 .. => .ca6363x10
  | .ca6364x5 .. => .ca6364x5
  | .ca6369 .. => .ca6369
  | .ca6369x4 .. => .ca6369x4
  | .ca6369x6 .. => .ca6369x6
  | .ca6370x2 .. => .ca6370x2
  | .ca6371 .. => .ca6371
  | .ca6414 .. => .ca6414

theorem healthAndCareSales_every_paragraph (x : HealthAndCareSalesQuestion) :
    coveredRows (healthAndCareSalesPlan x) (healthAndCareSalesCode x).words ∧
    consequence ⟨healthAndCareSalesCode x,some true,.healthAndCareSales x⟩ = .effect (.healthAndCareSales (decidePlan (healthAndCareSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exemptPurposeCertificatesCode : ExemptPurposeCertificatesQuestion → Code
  | .ca6369x7 .. => .ca6369x7
  | .ca6421 .. => .ca6421
  | .ca6423 .. => .ca6423

theorem exemptPurposeCertificates_every_paragraph (x : ExemptPurposeCertificatesQuestion) :
    coveredRows (exemptPurposeCertificatesPlan x) (exemptPurposeCertificatesCode x).words ∧
    consequence ⟨exemptPurposeCertificatesCode x,some true,.exemptPurposeCertificates x⟩ = .effect (.exemptPurposeCertificates (decidePlan (exemptPurposeCertificatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fleetAndOutboundSalesCode : FleetAndOutboundSalesQuestion → Code
  | .ca6366 .. => .ca6366
  | .ca6366x1 .. => .ca6366x1
  | .ca6368 .. => .ca6368
  | .ca6368x1 .. => .ca6368x1
  | .ca6368x2 .. => .ca6368x2
  | .ca6366x2 .. => .ca6366x2
  | .ca6380 .. => .ca6380
  | .ca6381 .. => .ca6381
  | .ca6388 .. => .ca6388
  | .ca6388x5v20234271 .. => .ca6388x5v20234271
  | .ca6388x5v20234272 .. => .ca6388x5v20234272
  | .ca6396 .. => .ca6396
  | .ca6402 .. => .ca6402
  | .ca6411 .. => .ca6411

theorem fleetAndOutboundSales_every_paragraph (x : FleetAndOutboundSalesQuestion) :
    coveredRows (fleetAndOutboundSalesPlan x) (fleetAndOutboundSalesCode x).words ∧
    consequence ⟨fleetAndOutboundSalesCode x,some true,.fleetAndOutboundSales x⟩ = .effect (.fleetAndOutboundSales (decidePlan (fleetAndOutboundSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def airAndMarineCarrierSalesCode : AirAndMarineCarrierSalesQuestion → Code
  | .ca6357x5 .. => .ca6357x5
  | .ca6385v20234421 .. => .ca6385v20234421
  | .ca6385v20234422 .. => .ca6385v20234422

theorem airAndMarineCarrierSales_every_paragraph (x : AirAndMarineCarrierSalesQuestion) :
    coveredRows (airAndMarineCarrierSalesPlan x) (airAndMarineCarrierSalesCode x).words ∧
    consequence ⟨airAndMarineCarrierSalesCode x,some true,.airAndMarineCarrierSales x⟩ = .effect (.airAndMarineCarrierSales (decidePlan (airAndMarineCarrierSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def industrySupplyPurchasesCode : IndustrySupplyPurchasesQuestion → Code
  | .ca411 .. => .ca411
  | .ca6353 .. => .ca6353
  | .ca6355 .. => .ca6355
  | .ca6356x5 .. => .ca6356x5
  | .ca6356x6 .. => .ca6356x6
  | .ca6357x7 .. => .ca6357x7

theorem industrySupplyPurchases_every_paragraph (x : IndustrySupplyPurchasesQuestion) :
    coveredRows (industrySupplyPurchasesPlan x) (industrySupplyPurchasesCode x).words ∧
    consequence ⟨industrySupplyPurchasesCode x,some true,.industrySupplyPurchases x⟩ = .effect (.industrySupplyPurchases (decidePlan (industrySupplyPurchasesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def historicContractReliefCode : HistoricContractReliefQuestion → Code
  | .ca6368x9 .. => .ca6368x9
  | .ca6376 .. => .ca6376
  | .ca6376x1 .. => .ca6376x1
  | .ca6376x2 .. => .ca6376x2

theorem historicContractRelief_every_paragraph (x : HistoricContractReliefQuestion) :
    coveredRows (historicContractReliefPlan x) (historicContractReliefCode x).words ∧
    consequence ⟨historicContractReliefCode x,some true,.historicContractRelief x⟩ = .effect (.historicContractRelief (decidePlan (historicContractReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def factoryAndMediaEquipmentCode : FactoryAndMediaEquipmentQuestion → Code
  | .ca6377x1 .. => .ca6377x1
  | .ca6378 .. => .ca6378

theorem factoryAndMediaEquipment_every_paragraph (x : FactoryAndMediaEquipmentQuestion) :
    coveredRows (factoryAndMediaEquipmentPlan x) (factoryAndMediaEquipmentCode x).words ∧
    consequence ⟨factoryAndMediaEquipmentCode x,some true,.factoryAndMediaEquipment x⟩ = .effect (.factoryAndMediaEquipment (decidePlan (factoryAndMediaEquipmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def periodicRetailFilingCode : PeriodicRetailFilingQuestion → Code
  | .ca6452 .. => .ca6452
  | .ca6452x05 .. => .ca6452x05
  | .ca6453 .. => .ca6453
  | .ca6455 .. => .ca6455
  | .ca6591x3 .. => .ca6591x3

theorem periodicRetailFiling_every_paragraph (x : PeriodicRetailFilingQuestion) :
    coveredRows (periodicRetailFilingPlan x) (periodicRetailFilingCode x).words ∧
    consequence ⟨periodicRetailFilingCode x,some true,.periodicRetailFiling x⟩ = .effect (.periodicRetailFiling (decidePlan (periodicRetailFilingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualUseAndLimitCode : AnnualUseAndLimitQuestion → Code
  | .ca6452x1 .. => .ca6452x1
  | .ca6452x2 .. => .ca6452x2
  | .ca6487x3 .. => .ca6487x3

theorem annualUseAndLimit_every_paragraph (x : AnnualUseAndLimitQuestion) :
    coveredRows (annualUseAndLimitPlan x) (annualUseAndLimitCode x).words ∧
    consequence ⟨annualUseAndLimitCode x,some true,.annualUseAndLimit x⟩ = .effect (.annualUseAndLimit (decidePlan (annualUseAndLimitPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specialSalesNoticeCode : SpecialSalesNoticeQuestion → Code
  | .ca6487x05 .. => .ca6487x05
  | .ca6487x06 .. => .ca6487x06
  | .ca6487x07 .. => .ca6487x07
  | .ca6487x2 .. => .ca6487x2

theorem specialSalesNotice_every_paragraph (x : SpecialSalesNoticeQuestion) :
    coveredRows (specialSalesNoticePlan x) (specialSalesNoticeCode x).words ∧
    consequence ⟨specialSalesNoticeCode x,some true,.specialSalesNotice x⟩ = .effect (.specialSalesNotice (decidePlan (specialSalesNoticePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def motorRetailAdvancesCode : MotorRetailAdvancesQuestion → Code
  | .ca6480 .. => .ca6480
  | .ca6480x1 .. => .ca6480x1
  | .ca6480x2 .. => .ca6480x2
  | .ca6480x4 .. => .ca6480x4
  | .ca6480x6 .. => .ca6480x6
  | .ca6480x9 .. => .ca6480x9

theorem motorRetailAdvances_every_paragraph (x : MotorRetailAdvancesQuestion) :
    coveredRows (motorRetailAdvancesPlan x) (motorRetailAdvancesCode x).words ∧
    consequence ⟨motorRetailAdvancesCode x,some true,.motorRetailAdvances x⟩ = .effect (.motorRetailAdvances (decidePlan (motorRetailAdvancesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def salesActSafeguardsCode : SalesActSafeguardsQuestion → Code
  | .ca7081 .. => .ca7081
  | .ca7083 .. => .ca7083
  | .ca7084 .. => .ca7084
  | .ca7085 .. => .ca7085
  | .ca7087 .. => .ca7087
  | .ca7088 .. => .ca7088
  | .ca7090 .. => .ca7090
  | .ca7091 .. => .ca7091
  | .ca7092 .. => .ca7092

theorem salesActSafeguards_every_paragraph (x : SalesActSafeguardsQuestion) :
    coveredRows (salesActSafeguardsPlan x) (salesActSafeguardsCode x).words ∧
    consequence ⟨salesActSafeguardsCode x,some true,.salesActSafeguards x⟩ = .effect (.salesActSafeguards (decidePlan (salesActSafeguardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca6073 => interpretationOf library vendorEventsAndFarmSalesCode vendorEventsAndFarmSalesPlan
      .vendorEventsAndFarmSales .vendorEventsAndFarmSales vendorEventsAndFarmSales_every_paragraph (.ca6073 (RetailTransactionsLaw.tradeMeet true))
  | .ca6073x2 => interpretationOf library vendorEventsAndFarmSalesCode vendorEventsAndFarmSalesPlan
      .vendorEventsAndFarmSales .vendorEventsAndFarmSales vendorEventsAndFarmSales_every_paragraph (.ca6073x2 (RetailTransactionsLaw.tradeMeet false))
  | .ca6074 => interpretationOf library vendorEventsAndFarmSalesCode vendorEventsAndFarmSalesPlan
      .vendorEventsAndFarmSales .vendorEventsAndFarmSales vendorEventsAndFarmSales_every_paragraph (.ca6074 (RetailTransactionsLaw.supplier 2))
  | .ca6075 => interpretationOf library vendorEventsAndFarmSalesCode vendorEventsAndFarmSalesPlan
      .vendorEventsAndFarmSales .vendorEventsAndFarmSales vendorEventsAndFarmSales_every_paragraph (.ca6075 dairyHay)
  | .ca6077 => interpretationOf library vendorEventsAndFarmSalesCode vendorEventsAndFarmSalesPlan
      .vendorEventsAndFarmSales .vendorEventsAndFarmSales vendorEventsAndFarmSales_every_paragraph (.ca6077 ⟨true,false,true,true⟩)
  | .ca6358 => interpretationOf library vendorEventsAndFarmSalesCode vendorEventsAndFarmSalesPlan
      .vendorEventsAndFarmSales .vendorEventsAndFarmSales vendorEventsAndFarmSales_every_paragraph (.ca6358 dairyHay.output)
  | .ca6358x1 => interpretationOf library vendorEventsAndFarmSalesCode vendorEventsAndFarmSalesPlan
      .vendorEventsAndFarmSales .vendorEventsAndFarmSales vendorEventsAndFarmSales_every_paragraph (.ca6358x1 ⟨false,false,false,true⟩)
  | .ca6358x5 => interpretationOf library vendorEventsAndFarmSalesCode vendorEventsAndFarmSalesPlan
      .vendorEventsAndFarmSales .vendorEventsAndFarmSales vendorEventsAndFarmSales_every_paragraph (.ca6358x5 (⟨2001,9,1⟩,true,true))
  | .ca6094 => interpretationOf library retailStockAndImportCode retailStockAndImportPlan
      .retailStockAndImport .retailStockAndImport retailStockAndImport_every_paragraph (.ca6094 (rentedEquipment 121))
  | .ca6094x5 => interpretationOf library retailStockAndImportCode retailStockAndImportPlan
      .retailStockAndImport .retailStockAndImport retailStockAndImport_every_paragraph (.ca6094x5 wrongCertificate)
  | .ca6243x1 => interpretationOf library retailStockAndImportCode retailStockAndImportPlan
      .retailStockAndImport .retailStockAndImport retailStockAndImport_every_paragraph (.ca6243x1 ⟨true,false,false,true,true⟩)
  | .ca6244 => interpretationOf library retailStockAndImportCode retailStockAndImportPlan
      .retailStockAndImport .retailStockAndImport retailStockAndImport_every_paragraph (.ca6244 ⟨false,true,true,.other,980000,⟨2025,1,12⟩⟩)
  | .ca6247 => interpretationOf library retailStockAndImportCode retailStockAndImportPlan
      .retailStockAndImport .retailStockAndImport retailStockAndImport_every_paragraph (.ca6247 (RetailTransactionsLaw.atWarehouse true))
  | .ca6248 => interpretationOf library retailStockAndImportCode retailStockAndImportPlan
      .retailStockAndImport .retailStockAndImport retailStockAndImport_every_paragraph (.ca6248 minorityShell)
  | .ca6055v2024349 => interpretationOf library chargedOffRetailTaxCode chargedOffRetailTaxPlan
      .chargedOffRetailTax .chargedOffRetailTax chargedOffRetailTax_every_paragraph (.ca6055v2024349 financedReceivable)
  | .ca6055v20243410 => interpretationOf library chargedOffRetailTaxCode chargedOffRetailTaxPlan
      .chargedOffRetailTax .chargedOffRetailTax chargedOffRetailTax_every_paragraph (.ca6055v20243410 retailerIn2028)
  | .ca6203x5v20243411 => interpretationOf library chargedOffRetailTaxCode chargedOffRetailTaxPlan
      .chargedOffRetailTax .chargedOffRetailTax chargedOffRetailTax_every_paragraph (.ca6203x5v20243411 financedReceivable)
  | .ca6203x5v20243412 => interpretationOf library chargedOffRetailTaxCode chargedOffRetailTaxPlan
      .chargedOffRetailTax .chargedOffRetailTax chargedOffRetailTax_every_paragraph (.ca6203x5v20243412 retailerIn2028)
  | .ca6150 => interpretationOf library homeSupportSalesApprovalCode homeSupportSalesApprovalPlan
      .homeSupportSalesApproval .homeSupportSalesApproval homeSupportSalesApproval_every_paragraph (.ca6150 careIfApproved)
  | .ca6151 => interpretationOf library homeSupportSalesApprovalCode homeSupportSalesApprovalPlan
      .homeSupportSalesApproval .homeSupportSalesApproval homeSupportSalesApproval_every_paragraph (.ca6151 careIfApproved)
  | .ca6170 => interpretationOf library homeSupportSalesApprovalCode homeSupportSalesApprovalPlan
      .homeSupportSalesApproval .homeSupportSalesApproval homeSupportSalesApproval_every_paragraph (.ca6170 careIfApproved)
  | .ca6359 => interpretationOf library diningAndFoodGoodsCode diningAndFoodGoodsPlan
      .diningAndFoodGoods .diningAndFoodGoods diningAndFoodGoods_every_paragraph (.ca6359 dairyStand)
  | .ca6363 => interpretationOf library diningAndFoodGoodsCode diningAndFoodGoodsPlan
      .diningAndFoodGoods .diningAndFoodGoods diningAndFoodGoods_every_paragraph (.ca6363 schoolTrip)
  | .ca6363x5 => interpretationOf library diningAndFoodGoodsCode diningAndFoodGoodsPlan
      .diningAndFoodGoods .diningAndFoodGoods diningAndFoodGoods_every_paragraph (.ca6363x5 ⟨true,true,true,true,true⟩)
  | .ca6363x6 => interpretationOf library diningAndFoodGoodsCode diningAndFoodGoodsPlan
      .diningAndFoodGoods .diningAndFoodGoods diningAndFoodGoods_every_paragraph (.ca6363x6 (SaleExemptionsLaw.communityMeal true))
  | .ca6359x8 => interpretationOf library diningAndFoodGoodsCode diningAndFoodGoodsPlan
      .diningAndFoodGoods .diningAndFoodGoods diningAndFoodGoods_every_paragraph (.ca6359x8 ⟨true,true,true,.atmosphereEnclosure false⟩)
  | .ca6364 => interpretationOf library diningAndFoodGoodsCode diningAndFoodGoodsPlan
      .diningAndFoodGoods .diningAndFoodGoods diningAndFoodGoods_every_paragraph (.ca6364 ⟨true,false,false,false,true⟩)
  | .ca6373 => interpretationOf library diningAndFoodGoodsCode diningAndFoodGoodsPlan
      .diningAndFoodGoods .diningAndFoodGoods diningAndFoodGoods_every_paragraph (.ca6373 ⟨SaleExemptionsLaw.groceries 5800,10000,true,200⟩)
  | .ca6361 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6361 (SaleExemptionsLaw.booth false))
  | .ca6361x1 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6361x1 (SaleExemptionsLaw.artsCenter false))
  | .ca6370 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6370 ⟨.authorizedLibraryFriendsOrEquivalent,true,false,true⟩)
  | .ca6370x5 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6370x5 ⟨.authorizedCityOrCountyMuseum true 5,true,false,true⟩)
  | .ca6359x2 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6359x2 (candySales 26))
  | .ca6359x4 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6359x4 (candySales 25))
  | .ca6359x45 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6359x45 ⟨SaleExemptionsLaw.libraryCopies,none,none,none⟩)
  | .ca6363x3 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6363x3 hospiceGoods)
  | .ca6363x4 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6363x4 (true,true,true))
  | .ca6375x5 => interpretationOf library volunteerAndMachineSalesCode volunteerAndMachineSalesPlan
      .volunteerAndMachineSales .volunteerAndMachineSales volunteerAndMachineSales_every_paragraph (.ca6375x5 ⟨⟨2014,1,1⟩,true,true,true,true,true⟩)
  | .ca6365 => interpretationOf library collectionAndSchoolLoansCode collectionAndSchoolLoansPlan
      .collectionAndSchoolLoans .collectionAndSchoolLoans collectionAndSchoolLoans_every_paragraph (.ca6365 (visitingArt 24))
  | .ca6366x3 => interpretationOf library collectionAndSchoolLoansCode collectionAndSchoolLoansPlan
      .collectionAndSchoolLoans .collectionAndSchoolLoans collectionAndSchoolLoans_every_paragraph (.ca6366x3 newGallery)
  | .ca6366x4 => interpretationOf library collectionAndSchoolLoansCode collectionAndSchoolLoansPlan
      .collectionAndSchoolLoans .collectionAndSchoolLoans collectionAndSchoolLoans_every_paragraph (.ca6366x4 (SaleExemptionsLaw.recovered true))
  | .ca6404 => interpretationOf library collectionAndSchoolLoansCode collectionAndSchoolLoansPlan
      .collectionAndSchoolLoans .collectionAndSchoolLoans collectionAndSchoolLoans_every_paragraph (.ca6404 schoolCamera)
  | .ca6362x4 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6362x4 ⟨softwareContract true,true,true,false,false,false,false⟩)
  | .ca6362x5 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6362x5 ⟨true,true,true,20000,8000,12000⟩)
  | .ca6362x7 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6362x7 (magazinePrint 1000))
  | .ca6362x8 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6362x8 (magazinePrint 999))
  | .ca6372 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6372 (SaleExemptionsLaw.mixedLicense false,true))
  | .ca6372x1 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6372x1 ⟨serviceContract,false,false,true,true,true,false⟩)
  | .ca6379x8 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6379x8 (true,true,1))
  | .ca6406v196924 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6406v196924 (.useTax GoodsLaw.leviesExample false))
  | .ca6406v20262318 => interpretationOf library retailMediaRightsCode retailMediaRightsPlan
      .retailMediaRights .retailMediaRights retailMediaRights_every_paragraph (.ca6406v20262318 (sellerOffset false))
  | .ca6363x10 => interpretationOf library healthAndCareSalesCode healthAndCareSalesPlan
      .healthAndCareSales .healthAndCareSales healthAndCareSales_every_paragraph (.ca6363x10 (SaleExemptionsLaw.needed (.napkin true true)))
  | .ca6364x5 => interpretationOf library healthAndCareSalesCode healthAndCareSalesPlan
      .healthAndCareSales .healthAndCareSales healthAndCareSales_every_paragraph (.ca6364x5 (.integratedPackManualOrAutomatedUnit true true,true))
  | .ca6369 => interpretationOf library healthAndCareSalesCode healthAndCareSalesPlan
      .healthAndCareSales .healthAndCareSales healthAndCareSales_every_paragraph (.ca6369 (prescribedBrace true))
  | .ca6369x4 => interpretationOf library healthAndCareSalesCode healthAndCareSalesPlan
      .healthAndCareSales .healthAndCareSales healthAndCareSales_every_paragraph (.ca6369x4 (SaleExemptionsLaw.accessibleSale ⟨2030,6,30⟩))
  | .ca6369x6 => interpretationOf library healthAndCareSalesCode healthAndCareSalesPlan
      .healthAndCareSales .healthAndCareSales healthAndCareSales_every_paragraph (.ca6369x6 (.medicinalCannabis true true true true))
  | .ca6370x2 => interpretationOf library healthAndCareSalesCode healthAndCareSalesPlan
      .healthAndCareSales .healthAndCareSales healthAndCareSales_every_paragraph (.ca6370x2 ⟨⟨2029,3,31⟩,.kit (lactationCase 999),some ⟨⟨2027,7,1⟩,true,true,true,true,true,true⟩⟩)
  | .ca6371 => interpretationOf library healthAndCareSalesCode healthAndCareSalesPlan
      .healthAndCareSales .healthAndCareSales healthAndCareSales_every_paragraph (.ca6371 (.tag true true))
  | .ca6414 => interpretationOf library healthAndCareSalesCode healthAndCareSalesPlan
      .healthAndCareSales .healthAndCareSales healthAndCareSales_every_paragraph (.ca6414 (SaleExemptionsLaw.noChargePatient true))
  | .ca6369x7 => interpretationOf library exemptPurposeCertificatesCode exemptPurposeCertificatesPlan
      .exemptPurposeCertificates .exemptPurposeCertificates exemptPurposeCertificates_every_paragraph (.ca6369x7 militaryResidence)
  | .ca6421 => interpretationOf library exemptPurposeCertificatesCode exemptPurposeCertificatesPlan
      .exemptPurposeCertificates .exemptPurposeCertificates exemptPurposeCertificates_every_paragraph (.ca6421 ⟨true,true,true,licensedCode,300000⟩)
  | .ca6423 => interpretationOf library exemptPurposeCertificatesCode exemptPurposeCertificatesPlan
      .exemptPurposeCertificates .exemptPurposeCertificates exemptPurposeCertificates_every_paragraph (.ca6423 (misuseOfExcise 6000000))
  | .ca6366 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6366 (SaleExemptionsLaw.atFiftyThousand true))
  | .ca6366x1 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6366x1 (SaleExemptionsLaw.atFiftyThousand false))
  | .ca6368 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6368 ⟨shippingCents false⟩)
  | .ca6368x1 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6368x1 ⟨shippingCents true⟩)
  | .ca6368x2 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6368x2 ⟨⟨2027,12,31⟩,true,true,3000000,72500,2027⟩)
  | .ca6366x2 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6366x2 exportNewCar)
  | .ca6380 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6380 ⟨true,false,false,false,true,true,true⟩)
  | .ca6381 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6381 (SaleExemptionsLaw.publicContract false))
  | .ca6388 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6388 (SaleExemptionsLaw.oldPlant,true))
  | .ca6388x5v20234271 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6388x5v20234271 (Shops.outgoing true 75,true))
  | .ca6388x5v20234272 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6388x5v20234272 (SaleExemptionsLaw.laterLoad false,true))
  | .ca6396 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6396 exportNewCar)
  | .ca6402 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6402 (.federalProperty true false false))
  | .ca6411 => interpretationOf library fleetAndOutboundSalesCode fleetAndOutboundSalesPlan
      .fleetAndOutboundSales .fleetAndOutboundSales fleetAndOutboundSales_every_paragraph (.ca6411 (.railroad true true true true))
  | .ca6357x5 => interpretationOf library airAndMarineCarrierSalesCode airAndMarineCarrierSalesPlan
      .airAndMarineCarrierSales .airAndMarineCarrierSales airAndMarineCarrierSales_every_paragraph (.ca6357x5 (SaleExemptionsLaw.refuelPlane true))
  | .ca6385v20234421 => interpretationOf library airAndMarineCarrierSalesCode airAndMarineCarrierSalesPlan
      .airAndMarineCarrierSales .airAndMarineCarrierSales airAndMarineCarrierSales_every_paragraph (.ca6385v20234421 bunkersInTransit)
  | .ca6385v20234422 => interpretationOf library airAndMarineCarrierSalesCode airAndMarineCarrierSalesPlan
      .airAndMarineCarrierSales .airAndMarineCarrierSales airAndMarineCarrierSales_every_paragraph (.ca6385v20234422 foreignFreight)
  | .ca411 => interpretationOf library industrySupplyPurchasesCode industrySupplyPurchasesPlan
      .industrySupplyPurchases .industrySupplyPurchases industrySupplyPurchases_every_paragraph (.ca411 ⟨true,false,false⟩)
  | .ca6353 => interpretationOf library industrySupplyPurchasesCode industrySupplyPurchasesPlan
      .industrySupplyPurchases .industrySupplyPurchases industrySupplyPurchases_every_paragraph (.ca6353 ⟨⟨2025,5,1⟩,.propane true true false false 0 true 30000,true⟩)
  | .ca6355 => interpretationOf library industrySupplyPurchasesCode industrySupplyPurchasesPlan
      .industrySupplyPurchases .industrySupplyPurchases industrySupplyPurchases_every_paragraph (.ca6355 (coinsAtLimit true))
  | .ca6356x5 => interpretationOf library industrySupplyPurchasesCode industrySupplyPurchasesPlan
      .industrySupplyPurchases .industrySupplyPurchases industrySupplyPurchases_every_paragraph (.ca6356x5 (harvestEquipment false))
  | .ca6356x6 => interpretationOf library industrySupplyPurchasesCode industrySupplyPurchasesPlan
      .industrySupplyPurchases .industrySupplyPurchases industrySupplyPurchases_every_paragraph (.ca6356x6 (harvestEquipment true))
  | .ca6357x7 => interpretationOf library industrySupplyPurchasesCode industrySupplyPurchasesPlan
      .industrySupplyPurchases .industrySupplyPurchases industrySupplyPurchases_every_paragraph (.ca6357x7 (.aviationGasoline,farmingRates))
  | .ca6368x9 => interpretationOf library historicContractReliefCode historicContractReliefPlan
      .historicContractRelief .historicContractRelief historicContractRelief_every_paragraph (.ca6368x9 busLeaseback)
  | .ca6376 => interpretationOf library historicContractReliefCode historicContractReliefPlan
      .historicContractRelief .historicContractRelief historicContractRelief_every_paragraph (.ca6376 (oldConstruction 19901231))
  | .ca6376x1 => interpretationOf library historicContractReliefCode historicContractReliefPlan
      .historicContractRelief .historicContractRelief historicContractRelief_every_paragraph (.ca6376x1 (oldConstruction 19910715))
  | .ca6376x2 => interpretationOf library historicContractReliefCode historicContractReliefPlan
      .historicContractRelief .historicContractRelief historicContractRelief_every_paragraph (.ca6376x2 (oldConstruction 19931231))
  | .ca6377x1 => interpretationOf library factoryAndMediaEquipmentCode factoryAndMediaEquipmentPlan
      .factoryAndMediaEquipment .factoryAndMediaEquipment factoryAndMediaEquipment_every_paragraph (.ca6377x1 powerInvestment)
  | .ca6378 => interpretationOf library factoryAndMediaEquipmentCode factoryAndMediaEquipmentPlan
      .factoryAndMediaEquipment .factoryAndMediaEquipment factoryAndMediaEquipment_every_paragraph (.ca6378 soundEditing)
  | .ca6452 => interpretationOf library periodicRetailFilingCode periodicRetailFilingPlan
      .periodicRetailFiling .periodicRetailFiling periodicRetailFiling_every_paragraph (.ca6452 ⟨⟨2025,12,30⟩,true,false,true,false,false⟩)
  | .ca6452x05 => interpretationOf library periodicRetailFilingCode periodicRetailFilingPlan
      .periodicRetailFiling .periodicRetailFiling periodicRetailFiling_every_paragraph (.ca6452x05 ⟨ReturnsAndCollectionLaw.jetQuarter true,[32000,14000],[26000]⟩)
  | .ca6453 => interpretationOf library periodicRetailFilingCode periodicRetailFilingPlan
      .periodicRetailFiling .periodicRetailFiling periodicRetailFiling_every_paragraph (.ca6453 (.soldSubjectUse 700000,54000))
  | .ca6455 => interpretationOf library periodicRetailFilingCode periodicRetailFilingPlan
      .periodicRetailFiling .periodicRetailFiling periodicRetailFiling_every_paragraph (.ca6455 ⟨true,true,false,some ⟨2025,5,31⟩,false⟩)
  | .ca6591x3 => interpretationOf library periodicRetailFilingCode periodicRetailFilingPlan
      .periodicRetailFiling .periodicRetailFiling periodicRetailFiling_every_paragraph (.ca6591x3 (ReturnsAndCollectionLaw.jetQuarter false))
  | .ca6452x1 => interpretationOf library annualUseAndLimitCode annualUseAndLimitPlan
      .annualUseAndLimit .annualUseAndLimit annualUseAndLimit_every_paragraph (.ca6452x1 halfUseReturn)
  | .ca6452x2 => interpretationOf library annualUseAndLimitCode annualUseAndLimitPlan
      .annualUseAndLimit .annualUseAndLimit annualUseAndLimit_every_paragraph (.ca6452x2 ⟨halfUseReturn.year,springPersonalPurchase 100000 7250,false,false,false⟩)
  | .ca6487x3 => interpretationOf library annualUseAndLimitCode annualUseAndLimitPlan
      .annualUseAndLimit .annualUseAndLimit annualUseAndLimit_every_paragraph (.ca6487x3 (separatedNotice 1))
  | .ca6487x05 => interpretationOf library specialSalesNoticeCode specialSalesNoticePlan
      .specialSalesNotice .specialSalesNotice specialSalesNotice_every_paragraph (.ca6487x05 ⟨ReturnsAndCollectionLaw.volunteer false,true,true,false⟩)
  | .ca6487x06 => interpretationOf library specialSalesNoticeCode specialSalesNoticePlan
      .specialSalesNotice .specialSalesNotice specialSalesNotice_every_paragraph (.ca6487x06 ⟨ReturnsAndCollectionLaw.volunteer true,true,true,false,false,false,false,true,false⟩)
  | .ca6487x07 => interpretationOf library specialSalesNoticeCode specialSalesNoticePlan
      .specialSalesNotice .specialSalesNotice specialSalesNotice_every_paragraph (.ca6487x07 marketInstallment)
  | .ca6487x2 => interpretationOf library specialSalesNoticeCode specialSalesNoticePlan
      .specialSalesNotice .specialSalesNotice specialSalesNotice_every_paragraph (.ca6487x2 leftInMarch)
  | .ca6480 => interpretationOf library motorRetailAdvancesCode motorRetailAdvancesPlan
      .motorRetailAdvances .motorRetailAdvances motorRetailAdvances_every_paragraph (.ca6480 dyedSale)
  | .ca6480x1 => interpretationOf library motorRetailAdvancesCode motorRetailAdvancesPlan
      .motorRetailAdvances .motorRetailAdvances motorRetailAdvances_every_paragraph (.ca6480x1 dyedLot)
  | .ca6480x2 => interpretationOf library motorRetailAdvancesCode motorRetailAdvancesPlan
      .motorRetailAdvances .motorRetailAdvances motorRetailAdvances_every_paragraph (.ca6480x2 ⟨dyedSale,true,false,true⟩)
  | .ca6480x4 => interpretationOf library motorRetailAdvancesCode motorRetailAdvancesPlan
      .motorRetailAdvances .motorRetailAdvances motorRetailAdvances_every_paragraph (.ca6480x4 ⟨dyedSale,38500,8500,⟨2025,6,30⟩,⟨2025,7,1⟩,true,ordinaryObservations⟩)
  | .ca6480x6 => interpretationOf library motorRetailAdvancesCode motorRetailAdvancesPlan
      .motorRetailAdvances .motorRetailAdvances motorRetailAdvances_every_paragraph (.ca6480x6 fuelChargeOff)
  | .ca6480x9 => interpretationOf library motorRetailAdvancesCode motorRetailAdvancesPlan
      .motorRetailAdvances .motorRetailAdvances motorRetailAdvances_every_paragraph (.ca6480x9 ⟨farmPrepaymentDemo 51,true,450000,50000,37500,77500,false,false,false⟩)
  | .ca7081 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7081 ⟨true,true,true,true⟩)
  | .ca7083 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7083 overlappingStay)
  | .ca7084 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7084 ⟨true,true,false,true,true,true,false,true⟩)
  | .ca7085 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7085 retailReviewYear)
  | .ca7087 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7087 receivablesOnly)
  | .ca7088 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7088 ⟨true,true,false,false⟩)
  | .ca7090 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7090 ⟨100,true,true,some 100,true,true,some 99⟩)
  | .ca7091 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7091 earlyRetailFees)
  | .ca7092 => interpretationOf library salesActSafeguardsCode salesActSafeguardsPlan
      .salesActSafeguards .salesActSafeguards salesActSafeguards_every_paragraph (.ca7092 inquiryExample)

def catalog : List Code := [
  .ca6073, .ca6073x2, .ca6074, .ca6075, .ca6077,
  .ca6358, .ca6358x1, .ca6358x5, .ca6094, .ca6094x5,
  .ca6243x1, .ca6244, .ca6247, .ca6248, .ca6055v2024349,
  .ca6055v20243410, .ca6203x5v20243411, .ca6203x5v20243412, .ca6150, .ca6151,
  .ca6170, .ca6359, .ca6363, .ca6363x5, .ca6363x6,
  .ca6359x8, .ca6364, .ca6373, .ca6361, .ca6361x1,
  .ca6370, .ca6370x5, .ca6359x2, .ca6359x4, .ca6359x45,
  .ca6363x3, .ca6363x4, .ca6375x5, .ca6365, .ca6366x3,
  .ca6366x4, .ca6404, .ca6362x4, .ca6362x5, .ca6362x7,
  .ca6362x8, .ca6372, .ca6372x1, .ca6379x8, .ca6406v196924,
  .ca6406v20262318, .ca6363x10, .ca6364x5, .ca6369, .ca6369x4,
  .ca6369x6, .ca6370x2, .ca6371, .ca6414, .ca6369x7,
  .ca6421, .ca6423, .ca6366, .ca6366x1, .ca6368,
  .ca6368x1, .ca6368x2, .ca6366x2, .ca6380, .ca6381,
  .ca6388, .ca6388x5v20234271, .ca6388x5v20234272, .ca6396, .ca6402,
  .ca6411, .ca6357x5, .ca6385v20234421, .ca6385v20234422, .ca411,
  .ca6353, .ca6355, .ca6356x5, .ca6356x6, .ca6357x7,
  .ca6368x9, .ca6376, .ca6376x1, .ca6376x2, .ca6377x1,
  .ca6378, .ca6452, .ca6452x05, .ca6453, .ca6455,
  .ca6591x3, .ca6452x1, .ca6452x2, .ca6487x3, .ca6487x05,
  .ca6487x06, .ca6487x07, .ca6487x2, .ca6480, .ca6480x1,
  .ca6480x2, .ca6480x4, .ca6480x6, .ca6480x9, .ca7081,
  .ca7083, .ca7084, .ca7085, .ca7087, .ca7088,
  .ca7090, .ca7091, .ca7092]
end TaxLaw.StateProcedureVendorEventsAndFarmSalesLaw

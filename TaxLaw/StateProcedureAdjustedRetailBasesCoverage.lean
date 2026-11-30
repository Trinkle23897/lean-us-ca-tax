import TaxLaw.StateProcedureAdjustedRetailBasesRules
namespace TaxLaw.StateProcedureAdjustedRetailBasesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def adjustedRetailBasesCode : AdjustedRetailBasesQuestion → Code
  | .ca6011x1 .. => .ca6011x1
  | .ca6012x1 .. => .ca6012x1
  | .ca6012x3v20253546 .. => .ca6012x3v20253546
  | .ca6012x3v20253547 .. => .ca6012x3v20253547
  | .ca6012x6 .. => .ca6012x6
  | .ca6012x7 .. => .ca6012x7

theorem adjustedRetailBases_every_paragraph (x : AdjustedRetailBasesQuestion) :
    coveredRows (adjustedRetailBasesPlan x) (adjustedRetailBasesCode x).words ∧
    consequence ⟨adjustedRetailBasesCode x,some true,.adjustedRetailBases x⟩ = .effect (.adjustedRetailBases (decidePlan (adjustedRetailBasesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mobileRetailBasesCode : MobileRetailBasesQuestion → Code
  | .ca6012x2 .. => .ca6012x2
  | .ca6012x8 .. => .ca6012x8
  | .ca6012x9 .. => .ca6012x9
  | .ca6276x1 .. => .ca6276x1
  | .ca6902x1 .. => .ca6902x1

theorem mobileRetailBases_every_paragraph (x : MobileRetailBasesQuestion) :
    coveredRows (mobileRetailBasesPlan x) (mobileRetailBasesCode x).words ∧
    consequence ⟨mobileRetailBasesCode x,some true,.mobileRetailBases x⟩ = .effect (.mobileRetailBases (decidePlan (mobileRetailBasesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def registeredAssetSalesCode : RegisteredAssetSalesQuestion → Code
  | .ca6092x5 .. => .ca6092x5
  | .ca6273 .. => .ca6273
  | .ca6275 .. => .ca6275
  | .ca6277 .. => .ca6277
  | .ca6282 .. => .ca6282
  | .ca6283 .. => .ca6283
  | .ca6285 .. => .ca6285

theorem registeredAssetSales_every_paragraph (x : RegisteredAssetSalesQuestion) :
    coveredRows (registeredAssetSalesPlan x) (registeredAssetSalesCode x).words ∧
    consequence ⟨registeredAssetSalesCode x,some true,.registeredAssetSales x⟩ = .effect (.registeredAssetSales (decidePlan (registeredAssetSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def registeredAssetPaymentsCode : RegisteredAssetPaymentsQuestion → Code
  | .ca6292 .. => .ca6292
  | .ca6293 .. => .ca6293
  | .ca6294 .. => .ca6294
  | .ca6295 .. => .ca6295

theorem registeredAssetPayments_every_paragraph (x : RegisteredAssetPaymentsQuestion) :
    coveredRows (registeredAssetPaymentsPlan x) (registeredAssetPaymentsCode x).words ∧
    consequence ⟨registeredAssetPaymentsCode x,some true,.registeredAssetPayments x⟩ = .effect (.registeredAssetPayments (decidePlan (registeredAssetPaymentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def manufacturedValuesCode : ManufacturedValuesQuestion → Code
  | .ca5801 .. => .ca5801
  | .ca5802 .. => .ca5802
  | .ca5803 .. => .ca5803
  | .ca5805 .. => .ca5805
  | .ca5812 .. => .ca5812
  | .ca5813 .. => .ca5813
  | .ca5814 .. => .ca5814

theorem manufacturedValues_every_paragraph (x : ManufacturedValuesQuestion) :
    coveredRows (manufacturedValuesPlan x) (manufacturedValuesCode x).words ∧
    consequence ⟨manufacturedValuesCode x,some true,.manufacturedValues x⟩ = .effect (.manufacturedValues (decidePlan (manufacturedValuesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def manufacturedAdministrationCode : ManufacturedAdministrationQuestion → Code
  | .ca5825 .. => .ca5825
  | .ca5830 .. => .ca5830
  | .ca5831 .. => .ca5831
  | .ca5832 .. => .ca5832

theorem manufacturedAdministration_every_paragraph (x : ManufacturedAdministrationQuestion) :
    coveredRows (manufacturedAdministrationPlan x) (manufacturedAdministrationCode x).words ∧
    consequence ⟨manufacturedAdministrationCode x,some true,.manufacturedAdministration x⟩ = .effect (.manufacturedAdministration (decidePlan (manufacturedAdministrationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessmentAdvocateCode : AssessmentAdvocateQuestion → Code
  | .ca5901 .. => .ca5901
  | .ca5904 .. => .ca5904
  | .ca5905 .. => .ca5905
  | .ca5906 .. => .ca5906
  | .ca5911 .. => .ca5911
  | .ca5909 .. => .ca5909

theorem assessmentAdvocate_every_paragraph (x : AssessmentAdvocateQuestion) :
    coveredRows (assessmentAdvocatePlan x) (assessmentAdvocateCode x).words ∧
    consequence ⟨assessmentAdvocateCode x,some true,.assessmentAdvocate x⟩ = .effect (.assessmentAdvocate (decidePlan (assessmentAdvocatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailRateChangesCode : RetailRateChangesQuestion → Code
  | .ca6201x7 .. => .ca6201x7
  | .ca6051x1 .. => .ca6051x1
  | .ca6051x15 .. => .ca6051x15
  | .ca6051x2 .. => .ca6051x2
  | .ca6051x4 .. => .ca6051x4
  | .ca6051x45 .. => .ca6051x45
  | .ca6051x5 .. => .ca6051x5
  | .ca6201x1 .. => .ca6201x1
  | .ca6201x15 .. => .ca6201x15
  | .ca6201x2 .. => .ca6201x2
  | .ca6201x4 .. => .ca6201x4
  | .ca6201x45 .. => .ca6201x45
  | .ca6201x5 .. => .ca6201x5

theorem retailRateChanges_every_paragraph (x : RetailRateChangesQuestion) :
    coveredRows (retailRateChangesPlan x) (retailRateChangesCode x).words ∧
    consequence ⟨retailRateChangesCode x,some true,.retailRateChanges x⟩ = .effect (.retailRateChanges (decidePlan (retailRateChangesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dieselSalesAndTransitCode : DieselSalesAndTransitQuestion → Code
  | .ca6051x8 .. => .ca6051x8
  | .ca6201x8 .. => .ca6201x8
  | .ca6357x1 .. => .ca6357x1
  | .ca6357x3 .. => .ca6357x3

theorem dieselSalesAndTransit_every_paragraph (x : DieselSalesAndTransitQuestion) :
    coveredRows (dieselSalesAndTransitPlan x) (dieselSalesAndTransitCode x).words ∧
    consequence ⟨dieselSalesAndTransitCode x,some true,.dieselSalesAndTransit x⟩ = .effect (.dieselSalesAndTransit (decidePlan (dieselSalesAndTransitPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ordinaryAndDigitalSaleCode : OrdinaryAndDigitalSaleQuestion → Code
  | .ca6006v19879153 .. => .ca6006v19879153
  | .ca6006v2026232 .. => .ca6006v2026232
  | .ca6010v19879154 .. => .ca6010v19879154
  | .ca6010v2026235 .. => .ca6010v2026235
  | .ca6009v2026233 .. => .ca6009v2026233
  | .ca6016v2026239 .. => .ca6016v2026239
  | .ca6010x9v198212742 .. => .ca6010x9v198212742
  | .ca6010x9v2026238 .. => .ca6010x9v2026238
  | .ca6016x1 .. => .ca6016x1
  | .ca6016x2 .. => .ca6016x2

theorem ordinaryAndDigitalSale_every_paragraph (x : OrdinaryAndDigitalSaleQuestion) :
    coveredRows (ordinaryAndDigitalSalePlan x) (ordinaryAndDigitalSaleCode x).words ∧
    consequence ⟨ordinaryAndDigitalSaleCode x,some true,.ordinaryAndDigitalSale x⟩ = .effect (.ordinaryAndDigitalSale (decidePlan (ordinaryAndDigitalSalePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailCapacityAndCounterfeitCode : RetailCapacityAndCounterfeitQuestion → Code
  | .ca6006x5 .. => .ca6006x5
  | .ca6007 .. => .ca6007
  | .ca6009x2 .. => .ca6009x2
  | .ca6014 .. => .ca6014
  | .ca6015 .. => .ca6015
  | .ca6021 .. => .ca6021

theorem retailCapacityAndCounterfeit_every_paragraph (x : RetailCapacityAndCounterfeitQuestion) :
    coveredRows (retailCapacityAndCounterfeitPlan x) (retailCapacityAndCounterfeitCode x).words ∧
    consequence ⟨retailCapacityAndCounterfeitCode x,some true,.retailCapacityAndCounterfeit x⟩ = .effect (.retailCapacityAndCounterfeit (decidePlan (retailCapacityAndCounterfeitPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailInvoiceMeasureCode : RetailInvoiceMeasureQuestion → Code
  | .ca6011 .. => .ca6011
  | .ca6012 .. => .ca6012
  | .ca6245x5 .. => .ca6245x5

theorem retailInvoiceMeasure_every_paragraph (x : RetailInvoiceMeasureQuestion) :
    coveredRows (retailInvoiceMeasurePlan x) (retailInvoiceMeasureCode x).words ∧
    consequence ⟨retailInvoiceMeasureCode x,some true,.retailInvoiceMeasure x⟩ = .effect (.retailInvoiceMeasure (decidePlan (retailInvoiceMeasurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recognizedTransferExceptionsCode : RecognizedTransferExceptionsQuestion → Code
  | .ca6010x3 .. => .ca6010x3
  | .ca6010x30 .. => .ca6010x30
  | .ca6010x50 .. => .ca6010x50
  | .ca6010x6 .. => .ca6010x6
  | .ca6010x65 .. => .ca6010x65
  | .ca6010x8v20252116 .. => .ca6010x8v20252116
  | .ca6010x8v20252117 .. => .ca6010x8v20252117
  | .ca6010x10 .. => .ca6010x10
  | .ca6010x15 .. => .ca6010x15

theorem recognizedTransferExceptions_every_paragraph (x : RecognizedTransferExceptionsQuestion) :
    coveredRows (recognizedTransferExceptionsPlan x) (recognizedTransferExceptionsCode x).words ∧
    consequence ⟨recognizedTransferExceptionsCode x,some true,.recognizedTransferExceptions x⟩ = .effect (.recognizedTransferExceptions (decidePlan (recognizedTransferExceptionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specialRetailConsumersCode : SpecialRetailConsumersQuestion → Code
  | .ca6018 .. => .ca6018
  | .ca6018x1 .. => .ca6018x1
  | .ca6018x10 .. => .ca6018x10
  | .ca6018x2 .. => .ca6018x2
  | .ca6018x6 .. => .ca6018x6

theorem specialRetailConsumers_every_paragraph (x : SpecialRetailConsumersQuestion) :
    coveredRows (specialRetailConsumersPlan x) (specialRetailConsumersCode x).words ∧
    consequence ⟨specialRetailConsumersCode x,some true,.specialRetailConsumers x⟩ = .effect (.specialRetailConsumers (decidePlan (specialRetailConsumersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def admissionToRetailAgreementCode : AdmissionToRetailAgreementQuestion → Code
  | .ca6026 .. => .ca6026
  | .ca6027 .. => .ca6027
  | .ca6029 .. => .ca6029
  | .ca6031 .. => .ca6031

theorem admissionToRetailAgreement_every_paragraph (x : AdmissionToRetailAgreementQuestion) :
    coveredRows (admissionToRetailAgreementPlan x) (admissionToRetailAgreementCode x).words ∧
    consequence ⟨admissionToRetailAgreementCode x,some true,.admissionToRetailAgreement x⟩ = .effect (.admissionToRetailAgreement (decidePlan (admissionToRetailAgreementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def marketParticipantsAndCapCode : MarketParticipantsAndCapQuestion → Code
  | .ca6041 .. => .ca6041
  | .ca6041x2 .. => .ca6041x2
  | .ca6041x5 .. => .ca6041x5
  | .ca6041x6 .. => .ca6041x6
  | .ca6044 .. => .ca6044
  | .ca6047 .. => .ca6047
  | .ca6049x5 .. => .ca6049x5

theorem marketParticipantsAndCap_every_paragraph (x : MarketParticipantsAndCapQuestion) :
    coveredRows (marketParticipantsAndCapPlan x) (marketParticipantsAndCapCode x).words ∧
    consequence ⟨marketParticipantsAndCapCode x,some true,.marketParticipantsAndCap x⟩ = .effect (.marketParticipantsAndCap (decidePlan (marketParticipantsAndCapPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailEngagementAndReceiptsCode : RetailEngagementAndReceiptsQuestion → Code
  | .ca6203v20113132 .. => .ca6203v20113132
  | .ca6203v2019345 .. => .ca6203v2019345
  | .ca6203v201954 .. => .ca6203v201954
  | .ca6203x1 .. => .ca6203x1
  | .ca6202 .. => .ca6202
  | .ca6202x7 .. => .ca6202x7
  | .ca6225v20233551 .. => .ca6225v20233551
  | .ca6225v20233552 .. => .ca6225v20233552

theorem retailEngagementAndReceipts_every_paragraph (x : RetailEngagementAndReceiptsQuestion) :
    coveredRows (retailEngagementAndReceiptsPlan x) (retailEngagementAndReceiptsCode x).words ∧
    consequence ⟨retailEngagementAndReceiptsCode x,some true,.retailEngagementAndReceipts x⟩ = .effect (.retailEngagementAndReceipts (decidePlan (retailEngagementAndReceiptsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailSellerLicensingCode : RetailSellerLicensingQuestion → Code
  | .ca6066 .. => .ca6066
  | .ca6066x3 .. => .ca6066x3
  | .ca6070x5 .. => .ca6070x5
  | .ca6071x1 .. => .ca6071x1
  | .ca6072 .. => .ca6072

theorem retailSellerLicensing_every_paragraph (x : RetailSellerLicensingQuestion) :
    coveredRows (retailSellerLicensingPlan x) (retailSellerLicensingCode x).words ∧
    consequence ⟨retailSellerLicensingCode x,some true,.retailSellerLicensing x⟩ = .effect (.retailSellerLicensing (decidePlan (retailSellerLicensingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca6011x1 => interpretationOf library adjustedRetailBasesCode adjustedRetailBasesPlan
      .adjustedRetailBases .adjustedRetailBases adjustedRetailBases_every_paragraph (.ca6011x1 cooperativeShop)
  | .ca6012x1 => interpretationOf library adjustedRetailBasesCode adjustedRetailBasesPlan
      .adjustedRetailBases .adjustedRetailBases adjustedRetailBases_every_paragraph (.ca6012x1 cooperativeShop)
  | .ca6012x3v20253546 => interpretationOf library adjustedRetailBasesCode adjustedRetailBasesPlan
      .adjustedRetailBases .adjustedRetailBases adjustedRetailBases_every_paragraph (.ca6012x3v20253546 (cancellationDeal false))
  | .ca6012x3v20253547 => interpretationOf library adjustedRetailBasesCode adjustedRetailBasesPlan
      .adjustedRetailBases .adjustedRetailBases adjustedRetailBases_every_paragraph (.ca6012x3v20253547 (cancellationDeal true))
  | .ca6012x6 => interpretationOf library adjustedRetailBasesCode adjustedRetailBasesPlan
      .adjustedRetailBases .adjustedRetailBases adjustedRetailBases_every_paragraph (.ca6012x6 schoolBuilding)
  | .ca6012x7 => interpretationOf library adjustedRetailBasesCode adjustedRetailBasesPlan
      .adjustedRetailBases .adjustedRetailBases adjustedRetailBases_every_paragraph (.ca6012x7 homePackage)
  | .ca6012x2 => interpretationOf library mobileRetailBasesCode mobileRetailBasesPlan
      .mobileRetailBases .mobileRetailBases mobileRetailBases_every_paragraph (.ca6012x2 (guideTransfer false))
  | .ca6012x8 => interpretationOf library mobileRetailBasesCode mobileRetailBasesPlan
      .mobileRetailBases .mobileRetailBases mobileRetailBases_every_paragraph (.ca6012x8 (newManufacturedPurchase true))
  | .ca6012x9 => interpretationOf library mobileRetailBasesCode mobileRetailBasesPlan
      .mobileRetailBases .mobileRetailBases mobileRetailBases_every_paragraph (.ca6012x9 (newManufacturedPurchase false))
  | .ca6276x1 => interpretationOf library mobileRetailBasesCode mobileRetailBasesPlan
      .mobileRetailBases .mobileRetailBases mobileRetailBases_every_paragraph (.ca6276x1 (guideTransfer true))
  | .ca6902x1 => interpretationOf library mobileRetailBasesCode mobileRetailBasesPlan
      .mobileRetailBases .mobileRetailBases mobileRetailBases_every_paragraph (.ca6902x1 historicalHomeClaim)
  | .ca6092x5 => interpretationOf library registeredAssetSalesCode registeredAssetSalesPlan
      .registeredAssetSales .registeredAssetSales registeredAssetSales_every_paragraph (.ca6092x5 salvageProof)
  | .ca6273 => interpretationOf library registeredAssetSalesCode registeredAssetSalesPlan
      .registeredAssetSales .registeredAssetSales registeredAssetSales_every_paragraph (.ca6273 sailingBoat)
  | .ca6275 => interpretationOf library registeredAssetSalesCode registeredAssetSalesPlan
      .registeredAssetSales .registeredAssetSales registeredAssetSales_every_paragraph (.ca6275 dealerVehicle)
  | .ca6277 => interpretationOf library registeredAssetSalesCode registeredAssetSalesPlan
      .registeredAssetSales .registeredAssetSales registeredAssetSales_every_paragraph (.ca6277 leaseBuyout)
  | .ca6282 => interpretationOf library registeredAssetSalesCode registeredAssetSalesPlan
      .registeredAssetSales .registeredAssetSales registeredAssetSales_every_paragraph (.ca6282 RetailTransactionsLaw.privateVehicle)
  | .ca6283 => interpretationOf library registeredAssetSalesCode registeredAssetSalesPlan
      .registeredAssetSales .registeredAssetSales registeredAssetSales_every_paragraph (.ca6283 (RetailTransactionsLaw.privateBoat true))
  | .ca6285 => interpretationOf library registeredAssetSalesCode registeredAssetSalesPlan
      .registeredAssetSales .registeredAssetSales registeredAssetSales_every_paragraph (.ca6285 (RetailTransactionsLaw.trustTransfer false))
  | .ca6292 => interpretationOf library registeredAssetPaymentsCode registeredAssetPaymentsPlan
      .registeredAssetPayments .registeredAssetPayments registeredAssetPayments_every_paragraph (.ca6292 (RetailTransactionsLaw.unpaid .home true))
  | .ca6293 => interpretationOf library registeredAssetPaymentsCode registeredAssetPaymentsPlan
      .registeredAssetPayments .registeredAssetPayments registeredAssetPayments_every_paragraph (.ca6293 (RetailTransactionsLaw.unpaid (.vehicle false false true) false))
  | .ca6294 => interpretationOf library registeredAssetPaymentsCode registeredAssetPaymentsPlan
      .registeredAssetPayments .registeredAssetPayments registeredAssetPayments_every_paragraph (.ca6294 (RetailTransactionsLaw.unpaid (.vessel true) true))
  | .ca6295 => interpretationOf library registeredAssetPaymentsCode registeredAssetPaymentsPlan
      .registeredAssetPayments .registeredAssetPayments registeredAssetPayments_every_paragraph (.ca6295 (Registration.dealerCase false))
  | .ca5801 => interpretationOf library manufacturedValuesCode manufacturedValuesPlan
      .manufacturedValues .manufacturedValues manufacturedValues_every_paragraph (.ca5801 earlyLocalHome)
  | .ca5802 => interpretationOf library manufacturedValuesCode manufacturedValuesPlan
      .manufacturedValues .manufacturedValues manufacturedValues_every_paragraph (.ca5802 homeAfterElection)
  | .ca5803 => interpretationOf library manufacturedValuesCode manufacturedValuesPlan
      .manufacturedValues .manufacturedValues manufacturedValues_every_paragraph (.ca5803 rentalAppraisal)
  | .ca5805 => interpretationOf library manufacturedValuesCode manufacturedValuesPlan
      .manufacturedValues .manufacturedValues manufacturedValues_every_paragraph (.ca5805 {earlyLocalHome with convertedToPart := false})
  | .ca5812 => interpretationOf library manufacturedValuesCode manufacturedValuesPlan
      .manufacturedValues .manufacturedValues manufacturedValues_every_paragraph (.ca5812 homeAfterElection)
  | .ca5813 => interpretationOf library manufacturedValuesCode manufacturedValuesPlan
      .manufacturedValues .manufacturedValues manufacturedValues_every_paragraph (.ca5813 deflatedHome)
  | .ca5814 => interpretationOf library manufacturedValuesCode manufacturedValuesPlan
      .manufacturedValues .manufacturedValues manufacturedValues_every_paragraph (.ca5814 convertedSale)
  | .ca5825 => interpretationOf library manufacturedAdministrationCode manufacturedAdministrationPlan
      .manufacturedAdministration .manufacturedAdministration manufacturedAdministration_every_paragraph (.ca5825 replacedUnit)
  | .ca5830 => interpretationOf library manufacturedAdministrationCode manufacturedAdministrationPlan
      .manufacturedAdministration .manufacturedAdministration manufacturedAdministration_every_paragraph (.ca5830 ⟨false,true,true,50000,5000,600⟩)
  | .ca5831 => interpretationOf library manufacturedAdministrationCode manufacturedAdministrationPlan
      .manufacturedAdministration .manufacturedAdministration manufacturedAdministration_every_paragraph (.ca5831 {annualNotice with after := 105000,annualInflationOnly5813 := false})
  | .ca5832 => interpretationOf library manufacturedAdministrationCode manufacturedAdministrationPlan
      .manufacturedAdministration .manufacturedAdministration manufacturedAdministration_every_paragraph (.ca5832 escrowRequest)
  | .ca5901 => interpretationOf library assessmentAdvocateCode assessmentAdvocatePlan
      .assessmentAdvocate .assessmentAdvocate assessmentAdvocate_every_paragraph (.ca5901 appraisalInquiry)
  | .ca5904 => interpretationOf library assessmentAdvocateCode assessmentAdvocatePlan
      .assessmentAdvocate .assessmentAdvocate assessmentAdvocate_every_paragraph (.ca5904 appraisalInquiry)
  | .ca5905 => interpretationOf library assessmentAdvocateCode assessmentAdvocatePlan
      .assessmentAdvocate .assessmentAdvocate assessmentAdvocate_every_paragraph (.ca5905 appraisalInquiry)
  | .ca5906 => interpretationOf library assessmentAdvocateCode assessmentAdvocatePlan
      .assessmentAdvocate .assessmentAdvocate assessmentAdvocate_every_paragraph (.ca5906 appraisalInquiry)
  | .ca5911 => interpretationOf library assessmentAdvocateCode assessmentAdvocatePlan
      .assessmentAdvocate .assessmentAdvocate assessmentAdvocate_every_paragraph (.ca5911 appraisalInquiry)
  | .ca5909 => interpretationOf library assessmentAdvocateCode assessmentAdvocatePlan
      .assessmentAdvocate .assessmentAdvocate assessmentAdvocate_every_paragraph (.ca5909 (SpecialAssets.oralOrWritten true))
  | .ca6201x7 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6201x7 (layerPurchase false ⟨2010,11,1⟩,false))
  | .ca6051x1 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6051x1 (layerPurchase true ⟨1990,12,31⟩))
  | .ca6051x15 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6051x15 earmarkedDeposit)
  | .ca6051x2 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6051x2 (realignmentCharge true))
  | .ca6051x4 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6051x4 (novemberCase true false))
  | .ca6051x45 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6051x45 (novemberCase true true))
  | .ca6051x5 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6051x5 (preRecoveryEnd true))
  | .ca6201x1 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6201x1 (layerPurchase false ⟨1990,12,31⟩))
  | .ca6201x15 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6201x15 earmarkedDeposit)
  | .ca6201x2 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6201x2 (realignmentCharge false))
  | .ca6201x4 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6201x4 (novemberCase false false))
  | .ca6201x45 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6201x45 (novemberCase false true))
  | .ca6201x5 => interpretationOf library retailRateChangesCode retailRateChangesPlan
      .retailRateChanges .retailRateChanges retailRateChanges_every_paragraph (.ca6201x5 (preRecoveryEnd false))
  | .ca6051x8 => interpretationOf library dieselSalesAndTransitCode dieselSalesAndTransitPlan
      .dieselSalesAndTransit .dieselSalesAndTransit dieselSalesAndTransit_every_paragraph (.ca6051x8 (dieselChargeCase true))
  | .ca6201x8 => interpretationOf library dieselSalesAndTransitCode dieselSalesAndTransitPlan
      .dieselSalesAndTransit .dieselSalesAndTransit dieselSalesAndTransit_every_paragraph (.ca6201x8 (dieselChargeCase false))
  | .ca6357x1 => interpretationOf library dieselSalesAndTransitCode dieselSalesAndTransitPlan
      .dieselSalesAndTransit .dieselSalesAndTransit dieselSalesAndTransit_every_paragraph (.ca6357x1 {dieselChargeCase true with lot := RetailTransactionsLaw.cropDiesel true .farm263A})
  | .ca6357x3 => interpretationOf library dieselSalesAndTransitCode dieselSalesAndTransitPlan
      .dieselSalesAndTransit .dieselSalesAndTransit dieselSalesAndTransit_every_paragraph (.ca6357x3 dieselChangeCase)
  | .ca6006v19879153 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6006v19879153 printerOrder)
  | .ca6006v2026232 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6006v2026232 licensedCode)
  | .ca6010v19879154 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6010v19879154 printerOrder)
  | .ca6010v2026235 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6010v2026235 licensedCode)
  | .ca6009v2026233 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6009v2026233 licensedCode)
  | .ca6016v2026239 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6016v2026239 licensedCode)
  | .ca6010x9v198212742 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6010x9v198212742 (softwareContract false))
  | .ca6010x9v2026238 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6010x9v2026238 (softwareContract true))
  | .ca6016x1 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6016x1 serviceContract)
  | .ca6016x2 => interpretationOf library ordinaryAndDigitalSaleCode ordinaryAndDigitalSalePlan
      .ordinaryAndDigitalSale .ordinaryAndDigitalSale ordinaryAndDigitalSale_every_paragraph (.ca6016x2 serviceContract)
  | .ca6006x5 => interpretationOf library retailCapacityAndCounterfeitCode retailCapacityAndCounterfeitPlan
      .retailCapacityAndCounterfeit .retailCapacityAndCounterfeit retailCapacityAndCounterfeit_every_paragraph (.ca6006x5 ⟨true,true,some ⟨true,true⟩,false,true⟩)
  | .ca6007 => interpretationOf library retailCapacityAndCounterfeitCode retailCapacityAndCounterfeitPlan
      .retailCapacityAndCounterfeit .retailCapacityAndCounterfeit retailCapacityAndCounterfeit_every_paragraph (.ca6007 sameDayLabel)
  | .ca6009x2 => interpretationOf library retailCapacityAndCounterfeitCode retailCapacityAndCounterfeitPlan
      .retailCapacityAndCounterfeit .retailCapacityAndCounterfeit retailCapacityAndCounterfeit_every_paragraph (.ca6009x2 sameDayLabel)
  | .ca6014 => interpretationOf library retailCapacityAndCounterfeitCode retailCapacityAndCounterfeitPlan
      .retailCapacityAndCounterfeit .retailCapacityAndCounterfeit retailCapacityAndCounterfeit_every_paragraph (.ca6014 magazineSales)
  | .ca6015 => interpretationOf library retailCapacityAndCounterfeitCode retailCapacityAndCounterfeitPlan
      .retailCapacityAndCounterfeit .retailCapacityAndCounterfeit retailCapacityAndCounterfeit_every_paragraph (.ca6015 {magazineSales with newspaperCarrier := true})
  | .ca6021 => interpretationOf library retailCapacityAndCounterfeitCode retailCapacityAndCounterfeitPlan
      .retailCapacityAndCounterfeit .retailCapacityAndCounterfeit retailCapacityAndCounterfeit_every_paragraph (.ca6021 ⟨.navy,true,true,true,true,none,false,35000⟩)
  | .ca6011 => interpretationOf library retailInvoiceMeasureCode retailInvoiceMeasurePlan
      .retailInvoiceMeasure .retailInvoiceMeasure retailInvoiceMeasure_every_paragraph (.ca6011 measureExample)
  | .ca6012 => interpretationOf library retailInvoiceMeasureCode retailInvoiceMeasurePlan
      .retailInvoiceMeasure .retailInvoiceMeasure retailInvoiceMeasure_every_paragraph (.ca6012 measureExample)
  | .ca6245x5 => interpretationOf library retailInvoiceMeasureCode retailInvoiceMeasurePlan
      .retailInvoiceMeasure .retailInvoiceMeasure retailInvoiceMeasure_every_paragraph (.ca6245x5 fuelPurchaseProof)
  | .ca6010x3 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x3 ⟨true,true,.proof⟩)
  | .ca6010x30 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x30 ⟨true,true,3,5,4,4⟩)
  | .ca6010x50 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x50 ⟨some 3,false,⟨false,true,false⟩,⟨false,false,true⟩,true,true,true⟩)
  | .ca6010x6 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x6 (studioService,.production))
  | .ca6010x65 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x65 ⟨⟨2025,1,1⟩,⟨2025,4,1⟩,true,false⟩)
  | .ca6010x8v20252116 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x8v20252116 (projectDelivery false))
  | .ca6010x8v20252117 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x8v20252117 (projectDelivery true))
  | .ca6010x10 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x10 (⟨2026,1,1⟩,⟨true,true,false,false,false⟩))
  | .ca6010x15 => interpretationOf library recognizedTransferExceptionsCode recognizedTransferExceptionsPlan
      .recognizedTransferExceptions .recognizedTransferExceptions recognizedTransferExceptions_every_paragraph (.ca6010x15 pawnTicket)
  | .ca6018 => interpretationOf library specialRetailConsumersCode specialRetailConsumersPlan
      .specialRetailConsumers .specialRetailConsumers specialRetailConsumers_every_paragraph (.ca6018 ⟨.pharmacist,true,.ophthalmic true,false,true,false⟩)
  | .ca6018x1 => interpretationOf library specialRetailConsumersCode specialRetailConsumersPlan
      .specialRetailConsumers .specialRetailConsumers specialRetailConsumers_every_paragraph (.ca6018x1 ⟨.veterinarian,true,.animalMedication (.soap false),true,true,false⟩)
  | .ca6018x10 => interpretationOf library specialRetailConsumersCode specialRetailConsumersPlan
      .specialRetailConsumers .specialRetailConsumers specialRetailConsumers_every_paragraph (.ca6018x10 (fundraisingYear,2031))
  | .ca6018x2 => interpretationOf library specialRetailConsumersCode specialRetailConsumersPlan
      .specialRetailConsumers .specialRetailConsumers specialRetailConsumers_every_paragraph (.ca6018x2 paidVendor)
  | .ca6018x6 => interpretationOf library specialRetailConsumersCode specialRetailConsumersPlan
      .specialRetailConsumers .specialRetailConsumers specialRetailConsumers_every_paragraph (.ca6018x6 qualifiedShop)
  | .ca6026 => interpretationOf library admissionToRetailAgreementCode admissionToRetailAgreementPlan
      .admissionToRetailAgreement .admissionToRetailAgreement admissionToRetailAgreement_every_paragraph (.ca6026 signatorySoftware)
  | .ca6027 => interpretationOf library admissionToRetailAgreementCode admissionToRetailAgreementPlan
      .admissionToRetailAgreement .admissionToRetailAgreement admissionToRetailAgreement_every_paragraph (.ca6027 ⟨1,1,1,1,1,1,1,true⟩)
  | .ca6029 => interpretationOf library admissionToRetailAgreementCode admissionToRetailAgreementPlan
      .admissionToRetailAgreement .admissionToRetailAgreement admissionToRetailAgreement_every_paragraph (.ca6029 signedAgreement)
  | .ca6031 => interpretationOf library admissionToRetailAgreementCode admissionToRetailAgreementPlan
      .admissionToRetailAgreement .admissionToRetailAgreement admissionToRetailAgreement_every_paragraph (.ca6031 signatorySoftware)
  | .ca6041 => interpretationOf library marketParticipantsAndCapCode marketParticipantsAndCapPlan
      .marketParticipantsAndCap .marketParticipantsAndCap marketParticipantsAndCap_every_paragraph (.ca6041 (buyerPlatformTotals.day,buyerPlatformTotals.sale))
  | .ca6041x2 => interpretationOf library marketParticipantsAndCapCode marketParticipantsAndCapPlan
      .marketParticipantsAndCap .marketParticipantsAndCap marketParticipantsAndCap_every_paragraph (.ca6041x2 ⟨⟨2025,6,27⟩,.tire,true⟩)
  | .ca6041x5 => interpretationOf library marketParticipantsAndCapCode marketParticipantsAndCapPlan
      .marketParticipantsAndCap .marketParticipantsAndCap marketParticipantsAndCap_every_paragraph (.ca6041x5 (⟨2025,1,1⟩,deliveryListing 396000 false))
  | .ca6041x6 => interpretationOf library marketParticipantsAndCapCode marketParticipantsAndCapPlan
      .marketParticipantsAndCap .marketParticipantsAndCap marketParticipantsAndCap_every_paragraph (.ca6041x6 ⟨⟨2023,1,1⟩,true,true,true,true,true,true,false⟩)
  | .ca6044 => interpretationOf library marketParticipantsAndCapCode marketParticipantsAndCapPlan
      .marketParticipantsAndCap .marketParticipantsAndCap marketParticipantsAndCap_every_paragraph (.ca6044 buyerPlatformTotals)
  | .ca6047 => interpretationOf library marketParticipantsAndCapCode marketParticipantsAndCapPlan
      .marketParticipantsAndCap .marketParticipantsAndCap marketParticipantsAndCap_every_paragraph (.ca6047 platformClaimExample)
  | .ca6049x5 => interpretationOf library marketParticipantsAndCapCode marketParticipantsAndCapPlan
      .marketParticipantsAndCap .marketParticipantsAndCap marketParticipantsAndCap_every_paragraph (.ca6049x5 ⟨⟨2019,10,1⟩,true,true⟩)
  | .ca6203v20113132 => interpretationOf library retailEngagementAndReceiptsCode retailEngagementAndReceiptsPlan
      .retailEngagementAndReceipts .retailEngagementAndReceipts retailEngagementAndReceipts_every_paragraph (.ca6203v20113132 historicShow)
  | .ca6203v2019345 => interpretationOf library retailEngagementAndReceiptsCode retailEngagementAndReceiptsPlan
      .retailEngagementAndReceipts .retailEngagementAndReceipts retailEngagementAndReceipts_every_paragraph (.ca6203v2019345 (marketplaceOrder true))
  | .ca6203v201954 => interpretationOf library retailEngagementAndReceiptsCode retailEngagementAndReceiptsPlan
      .retailEngagementAndReceipts .retailEngagementAndReceipts retailEngagementAndReceipts_every_paragraph (.ca6203v201954 contingentReferral)
  | .ca6203x1 => interpretationOf library retailEngagementAndReceiptsCode retailEngagementAndReceiptsPlan
      .retailEngagementAndReceipts .retailEngagementAndReceipts retailEngagementAndReceipts_every_paragraph (.ca6203x1 newDealer)
  | .ca6202 => interpretationOf library retailEngagementAndReceiptsCode retailEngagementAndReceiptsPlan
      .retailEngagementAndReceipts .retailEngagementAndReceipts retailEngagementAndReceipts_every_paragraph (.ca6202 documentedRetailUse)
  | .ca6202x7 => interpretationOf library retailEngagementAndReceiptsCode retailEngagementAndReceiptsPlan
      .retailEngagementAndReceipts .retailEngagementAndReceipts retailEngagementAndReceipts_every_paragraph (.ca6202x7 ⟨true,false,true,true,true,[(60000,72500)]⟩)
  | .ca6225v20233551 => interpretationOf library retailEngagementAndReceiptsCode retailEngagementAndReceiptsPlan
      .retailEngagementAndReceipts .retailEngagementAndReceipts retailEngagementAndReceipts_every_paragraph (.ca6225v20233551 (tradeBuyer 2028))
  | .ca6225v20233552 => interpretationOf library retailEngagementAndReceiptsCode retailEngagementAndReceiptsPlan
      .retailEngagementAndReceipts .retailEngagementAndReceipts retailEngagementAndReceipts_every_paragraph (.ca6225v20233552 (tradeBuyer 2029))
  | .ca6066 => interpretationOf library retailSellerLicensingCode retailSellerLicensingPlan
      .retailSellerLicensing .retailSellerLicensing retailSellerLicensing_every_paragraph (.ca6066 (RetailTransactionsLaw.twoLocations true))
  | .ca6066x3 => interpretationOf library retailSellerLicensingCode retailSellerLicensingPlan
      .retailSellerLicensing .retailSellerLicensing retailSellerLicensing_every_paragraph (.ca6066x3 ⟨true,true,some ⟨2025,4,15⟩,true⟩)
  | .ca6070x5 => interpretationOf library retailSellerLicensingCode retailSellerLicensingPlan
      .retailSellerLicensing .retailSellerLicensing retailSellerLicensing_every_paragraph (.ca6070x5 (refusedSeller 2))
  | .ca6071x1 => interpretationOf library retailSellerLicensingCode retailSellerLicensingPlan
      .retailSellerLicensing .retailSellerLicensing retailSellerLicensing_every_paragraph (.ca6071x1 (Permits.predecessor 8000))
  | .ca6072 => interpretationOf library retailSellerLicensingCode retailSellerLicensingPlan
      .retailSellerLicensing .retailSellerLicensing retailSellerLicensing_every_paragraph (.ca6072 (⟨false,true,true,true,600000,⟨2025,3,29⟩⟩,⟨2025,5,1⟩,ordinaryObservations))

def catalog : List Code := [
  .ca6011x1, .ca6012x1, .ca6012x3v20253546, .ca6012x3v20253547, .ca6012x6,
  .ca6012x7, .ca6012x2, .ca6012x8, .ca6012x9, .ca6276x1,
  .ca6902x1, .ca6092x5, .ca6273, .ca6275, .ca6277,
  .ca6282, .ca6283, .ca6285, .ca6292, .ca6293,
  .ca6294, .ca6295, .ca5801, .ca5802, .ca5803,
  .ca5805, .ca5812, .ca5813, .ca5814, .ca5825,
  .ca5830, .ca5831, .ca5832, .ca5901, .ca5904,
  .ca5905, .ca5906, .ca5911, .ca5909, .ca6201x7,
  .ca6051x1, .ca6051x15, .ca6051x2, .ca6051x4, .ca6051x45,
  .ca6051x5, .ca6201x1, .ca6201x15, .ca6201x2, .ca6201x4,
  .ca6201x45, .ca6201x5, .ca6051x8, .ca6201x8, .ca6357x1,
  .ca6357x3, .ca6006v19879153, .ca6006v2026232, .ca6010v19879154, .ca6010v2026235,
  .ca6009v2026233, .ca6016v2026239, .ca6010x9v198212742, .ca6010x9v2026238, .ca6016x1,
  .ca6016x2, .ca6006x5, .ca6007, .ca6009x2, .ca6014,
  .ca6015, .ca6021, .ca6011, .ca6012, .ca6245x5,
  .ca6010x3, .ca6010x30, .ca6010x50, .ca6010x6, .ca6010x65,
  .ca6010x8v20252116, .ca6010x8v20252117, .ca6010x10, .ca6010x15, .ca6018,
  .ca6018x1, .ca6018x10, .ca6018x2, .ca6018x6, .ca6026,
  .ca6027, .ca6029, .ca6031, .ca6041, .ca6041x2,
  .ca6041x5, .ca6041x6, .ca6044, .ca6047, .ca6049x5,
  .ca6203v20113132, .ca6203v2019345, .ca6203v201954, .ca6203x1, .ca6202,
  .ca6202x7, .ca6225v20233551, .ca6225v20233552, .ca6066, .ca6066x3,
  .ca6070x5, .ca6071x1, .ca6072]
end TaxLaw.StateProcedureAdjustedRetailBasesLaw

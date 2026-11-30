import TaxLaw.SingleDecisionsRecordedFuelFrom7318Rules
namespace TaxLaw.SingleDecisionsRecordedFuelFrom7318Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedFuelFrom7318Code : RecordedFuelFrom7318Question → Code
  | .alcoholBlendCA7318 .. => .alcoholBlendCA7318
  | .roadCA7319 .. => .roadCA7319
  | .industrialCA7322 .. => .industrialCA7322
  | .licensedIndustrialCA7323 .. => .licensedIndustrialCA7323
  | .vehicleCA7325 .. => .vehicleCA7325
  | .coveredCA7326 .. => .coveredCA7326
  | .poweredHighwayCA7327 .. => .poweredHighwayCA7327
  | .poweredTrainCA7328 .. => .poweredTrainCA7328
  | .fuelPersonCA7329 .. => .fuelPersonCA7329
  | .operatorCA7331 .. => .operatorCA7331
  | .positionCA7332 .. => .positionCA7332
  | .mechanismCA7333 .. => .mechanismCA7333
  | .operatorCA7334 .. => .operatorCA7334
  | .refineryClassCA7335 .. => .refineryClassCA7335
  | .removedCA7336 .. => .removedCA7336
  | .productionCA7339_1 .. => .productionCA7339_1
  | .terminalClassCA7339 .. => .terminalClassCA7339
  | .operatorCA7340 .. => .operatorCA7340
  | .railOperatorCA7342 .. => .railOperatorCA7342
  | .vesselClassCA7343 .. => .vesselClassCA7343
  | .vesselOperatorCA7344 .. => .vesselOperatorCA7344
  | .taxPaidCA7345 .. => .taxPaidCA7345
  | .atRackCA7362 .. => .atRackCA7362
  | .contextCA7385 .. => .contextCA7385
  | .aircraftCA7386 .. => .aircraftCA7386
  | .jetFuelCA7387 .. => .jetFuelCA7387
  | .jetDealerCA7388 .. => .jetDealerCA7388
  | .jetTankCA7390 .. => .jetTankCA7390
  | .jetUseCA7391 .. => .jetUseCA7391
  | .permitFirstCA7395 .. => .permitFirstCA7395
  | .issueCA7396 .. => .issueCA7396
  | .toAeronauticsCA7398 .. => .toAeronauticsCA7398
  | .permitCA7403_1 .. => .permitCA7403_1
  | .nontransferableCA7453 .. => .nontransferableCA7453
  | .industryCA7460 .. => .industryCA7460
  | .carrierCA7470 .. => .carrierCA7470

theorem recordedFuelFrom7318_every_paragraph (x : RecordedFuelFrom7318Question) :
    coveredRows (recordedFuelFrom7318Plan x) (recordedFuelFrom7318Code x).words ∧
    consequence ⟨recordedFuelFrom7318Code x,some true,.recordedFuelFrom7318 x⟩ = .effect (.recordedFuelFrom7318 (decidePlan (recordedFuelFrom7318Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedFuelFrom7493Code : RecordedFuelFrom7493Question → Code
  | .serviceCA7493 .. => .serviceCA7493
  | .permitCauseCA7505 .. => .permitCauseCA7505
  | .showCauseCA7507 .. => .showCauseCA7507
  | .opportunityCA7508 .. => .opportunityCA7508
  | .remainingStockCA7509 .. => .remainingStockCA7509
  | .restorePermitCA7510 .. => .restorePermitCA7510
  | .revokedCA7511 .. => .revokedCA7511
  | .listAgentsCA7520 .. => .listAgentsCA7520
  | .personnelCA8252 .. => .personnelCA8252
  | .booksCA8253 .. => .booksCA8253
  | .receiptsCA8301 .. => .receiptsCA8301
  | .inspectionCA8303 .. => .inspectionCA8303
  | .underOathCA8304 .. => .underOathCA8304
  | .transportCA8352_2 .. => .transportCA8352_2
  | .appropriationCA8352 .. => .appropriationCA8352
  | .reportCostCA8352_9 .. => .reportCostCA8352_9
  | .monthlyCA8353 .. => .monthlyCA8353
  | .advanceCA8359 .. => .advanceCA8359
  | .expensesCA8360 .. => .expensesCA8360
  | .licenseOffenseCA8403 .. => .licenseOffenseCA8403
  | .definitionsCA8500 .. => .definitionsCA8500
  | .regionalRateCA8502 .. => .regionalRateCA8502
  | .countyCA8505 .. => .countyCA8505
  | .contractCA8506 .. => .contractCA8506
  | .twoTransfersCA8508 .. => .twoTransfersCA8508
  | .expenseCA8509 .. => .expenseCA8509
  | .sponsorCA8510 .. => .sponsorCA8510
  | .oversightCA8511 .. => .oversightCA8511
  | .amendPlanCA8512 .. => .amendPlanCA8512
  | .issuanceCA8515 .. => .issuanceCA8515
  | .interestCA8517 .. => .interestCA8517
  | .earlyRedemptionCA8518 .. => .earlyRedemptionCA8518
  | .paymentCA8519 .. => .paymentCA8519
  | .deliveryCA8522 .. => .deliveryCA8522
  | .bondFundCA8523 .. => .bondFundCA8523
  | .investmentCA8526 .. => .investmentCA8526

theorem recordedFuelFrom7493_every_paragraph (x : RecordedFuelFrom7493Question) :
    coveredRows (recordedFuelFrom7493Plan x) (recordedFuelFrom7493Code x).words ∧
    consequence ⟨recordedFuelFrom7493Code x,some true,.recordedFuelFrom7493 x⟩ = .effect (.recordedFuelFrom7493 (decidePlan (recordedFuelFrom7493Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedFuelFrom8603Code : RecordedFuelFrom8603Question → Code
  | .vehiclesCA8603 .. => .vehiclesCA8603
  | .personCA8606 .. => .personCA8606
  | .usesCA8607 .. => .usesCA8607
  | .saleCA8611 .. => .saleCA8611
  | .tankCA8612 .. => .tankCA8612
  | .naturalCA8613 .. => .naturalCA8613
  | .standardCA8615 .. => .standardCA8615
  | .interstateCA8619 .. => .interstateCA8619
  | .forestCA8653_1 .. => .forestCA8653_1
  | .offRoadCA8653 .. => .offRoadCA8653
  | .interstateRuleCA8691 .. => .interstateRuleCA8691
  | .permitCA8701 .. => .permitCA8701
  | .userIssuanceCA8703 .. => .userIssuanceCA8703
  | .revokeUserCA8704 .. => .revokeUserCA8704
  | .unlawfulUserCA8705 .. => .unlawfulUserCA8705
  | .impoundCA8706 .. => .impoundCA8706
  | .restorePermitCA8707 .. => .restorePermitCA8707
  | .permitCA8711 .. => .permitCA8711
  | .vendorIssuanceCA8713 .. => .vendorIssuanceCA8713
  | .vendorRevocationCA8714 .. => .vendorRevocationCA8714
  | .vendorActsCA8715 .. => .vendorActsCA8715
  | .receiptDutyCA8734 .. => .receiptDutyCA8734
  | .vendorProcedureCA8735 .. => .vendorProcedureCA8735
  | .receiptsCA9253 .. => .receiptsCA9253
  | .booksCA9254 .. => .booksCA9254
  | .dmvInquiryCA9256 .. => .dmvInquiryCA9256
  | .transferWithScheduleCA9301 .. => .transferWithScheduleCA9301
  | .refundFirstCA9303 .. => .refundFirstCA9303
  | .useOffenseCA9351 .. => .useOffenseCA9351
  | .reportsCA9352 .. => .reportsCA9352
  | .falseReturnCA9353 .. => .falseReturnCA9353
  | .residualCA9354 .. => .residualCA9354
  | .supersedeCA9405 .. => .supersedeCA9405
  | .contractorCA9410 .. => .contractorCA9410
  | .agreementCA9411 .. => .agreementCA9411
  | .refundLaterCA9425 .. => .refundLaterCA9425

theorem recordedFuelFrom8603_every_paragraph (x : RecordedFuelFrom8603Question) :
    coveredRows (recordedFuelFrom8603Plan x) (recordedFuelFrom8603Code x).words ∧
    consequence ⟨recordedFuelFrom8603Code x,some true,.recordedFuelFrom8603 x⟩ = .effect (.recordedFuelFrom8603 (decidePlan (recordedFuelFrom8603Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedFuelFrom9432Code : RecordedFuelFrom9432Question → Code
  | .reserveCA9432 .. => .reserveCA9432
  | .administrationCA9433 .. => .administrationCA9433
  | .valleyCA9502_5 .. => .valleyCA9502_5
  | .countyTransfersCA9505 .. => .countyTransfersCA9505
  | .ordinanceCA9506 .. => .ordinanceCA9506

theorem recordedFuelFrom9432_every_paragraph (x : RecordedFuelFrom9432Question) :
    coveredRows (recordedFuelFrom9432Plan x) (recordedFuelFrom9432Code x).words ∧
    consequence ⟨recordedFuelFrom9432Code x,some true,.recordedFuelFrom9432 x⟩ = .effect (.recordedFuelFrom9432 (decidePlan (recordedFuelFrom9432Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .alcoholBlendCA7318 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.alcoholBlendCA7318 true 125 15000)
  | .roadCA7319 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.roadCA7319 true true)
  | .industrialCA7322 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.industrialCA7322 true true)
  | .licensedIndustrialCA7323 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.licensedIndustrialCA7323 true true)
  | .vehicleCA7325 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.vehicleCA7325 true true false)
  | .coveredCA7326 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.coveredCA7326 true true true true true true true true true)
  | .poweredHighwayCA7327 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.poweredHighwayCA7327 true true true)
  | .poweredTrainCA7328 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.poweredTrainCA7328 true true)
  | .fuelPersonCA7329 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.fuelPersonCA7329 true true true)
  | .operatorCA7331 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.operatorCA7331 true true true)
  | .positionCA7332 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.positionCA7332 true true true)
  | .mechanismCA7333 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.mechanismCA7333 true true)
  | .operatorCA7334 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.operatorCA7334 true true true)
  | .refineryClassCA7335 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.refineryClassCA7335 true true)
  | .removedCA7336 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.removedCA7336 true true true)
  | .productionCA7339_1 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.productionCA7339_1 true false)
  | .terminalClassCA7339 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.terminalClassCA7339 true true true)
  | .operatorCA7340 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.operatorCA7340 true true true)
  | .railOperatorCA7342 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.railOperatorCA7342 true true)
  | .vesselClassCA7343 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.vesselClassCA7343 true true)
  | .vesselOperatorCA7344 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.vesselOperatorCA7344 true true)
  | .taxPaidCA7345 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.taxPaidCA7345 true 125)
  | .atRackCA7362 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.atRackCA7362 125 true true)
  | .contextCA7385 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.contextCA7385 true false)
  | .aircraftCA7386 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.aircraftCA7386 true false)
  | .jetFuelCA7387 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.jetFuelCA7387 true true)
  | .jetDealerCA7388 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.jetDealerCA7388 true true true)
  | .jetTankCA7390 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.jetTankCA7390 true true)
  | .jetUseCA7391 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.jetUseCA7391 true true)
  | .permitFirstCA7395 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.permitFirstCA7395 true)
  | .issueCA7396 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.issueCA7396 true true)
  | .toAeronauticsCA7398 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.toAeronauticsCA7398 15000 125)
  | .permitCA7403_1 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.permitCA7403_1 true true)
  | .nontransferableCA7453 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.nontransferableCA7453 true true true true true)
  | .industryCA7460 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.industryCA7460 true true true true)
  | .carrierCA7470 => interpretationOf library recordedFuelFrom7318Code recordedFuelFrom7318Plan
      .recordedFuelFrom7318 .recordedFuelFrom7318 recordedFuelFrom7318_every_paragraph (.carrierCA7470 true true ⟨2025,4,16⟩ true true)
  | .serviceCA7493 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.serviceCA7493 true true)
  | .permitCauseCA7505 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.permitCauseCA7505 true true)
  | .showCauseCA7507 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.showCauseCA7507 true ⟨2025,4,16⟩)
  | .opportunityCA7508 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.opportunityCA7508 true true true)
  | .remainingStockCA7509 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.remainingStockCA7509 true true true true 125)
  | .restorePermitCA7510 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.restorePermitCA7510 true true true 125 true)
  | .revokedCA7511 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.revokedCA7511 true true)
  | .listAgentsCA7520 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.listAgentsCA7520 true)
  | .personnelCA8252 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.personnelCA8252 true)
  | .booksCA8253 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.booksCA8253 true true true)
  | .receiptsCA8301 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.receiptsCA8301 true true)
  | .inspectionCA8303 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.inspectionCA8303 true true)
  | .underOathCA8304 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.underOathCA8304 true true)
  | .transportCA8352_2 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.transportCA8352_2 true)
  | .appropriationCA8352 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.appropriationCA8352 true true)
  | .reportCostCA8352_9 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.reportCostCA8352_9 125 15000)
  | .monthlyCA8353 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.monthlyCA8353 ⟨2025,4,16⟩ 125)
  | .advanceCA8359 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.advanceCA8359 true 125)
  | .expensesCA8360 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.expensesCA8360 true true true)
  | .licenseOffenseCA8403 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.licenseOffenseCA8403 true true)
  | .definitionsCA8500 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.definitionsCA8500 true)
  | .regionalRateCA8502 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.regionalRateCA8502 true true true 2025 2025 2025 125 125)
  | .countyCA8505 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.countyCA8505 true true)
  | .contractCA8506 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.contractCA8506 true 15000 125)
  | .twoTransfersCA8508 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.twoTransfersCA8508 15000 15000 125)
  | .expenseCA8509 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.expenseCA8509 true true true 125 125)
  | .sponsorCA8510 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.sponsorCA8510 true false)
  | .oversightCA8511 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.oversightCA8511 true true)
  | .amendPlanCA8512 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.amendPlanCA8512 125 125 125 true)
  | .issuanceCA8515 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.issuanceCA8515 125 125 125 125 125)
  | .interestCA8517 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.interestCA8517 [125] 125 3)
  | .earlyRedemptionCA8518 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.earlyRedemptionCA8518 true true true)
  | .paymentCA8519 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.paymentCA8519 true true)
  | .deliveryCA8522 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.deliveryCA8522 true true true)
  | .bondFundCA8523 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.bondFundCA8523 125 125 true true)
  | .investmentCA8526 => interpretationOf library recordedFuelFrom7493Code recordedFuelFrom7493Plan
      .recordedFuelFrom7493 .recordedFuelFrom7493 recordedFuelFrom7493_every_paragraph (.investmentCA8526 true true true)
  | .vehiclesCA8603 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.vehiclesCA8603 true true false)
  | .personCA8606 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.personCA8606 true true true)
  | .usesCA8607 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.usesCA8607 true true true true)
  | .saleCA8611 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.saleCA8611 true true true true)
  | .tankCA8612 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.tankCA8612 true false)
  | .naturalCA8613 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.naturalCA8613 true true)
  | .standardCA8615 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.standardCA8615 125 125)
  | .interstateCA8619 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.interstateCA8619 true true)
  | .forestCA8653_1 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.forestCA8653_1 true true true)
  | .offRoadCA8653 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.offRoadCA8653 true true)
  | .interstateRuleCA8691 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.interstateRuleCA8691 true ⟨2025,4,16⟩)
  | .permitCA8701 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.permitCA8701 true true true)
  | .userIssuanceCA8703 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.userIssuanceCA8703 true true true true)
  | .revokeUserCA8704 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.revokeUserCA8704 true true true 125)
  | .unlawfulUserCA8705 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.unlawfulUserCA8705 true true true true)
  | .impoundCA8706 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.impoundCA8706 true true true true)
  | .restorePermitCA8707 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.restorePermitCA8707 true true true 125 true)
  | .permitCA8711 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.permitCA8711 true false)
  | .vendorIssuanceCA8713 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.vendorIssuanceCA8713 true true true true)
  | .vendorRevocationCA8714 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.vendorRevocationCA8714 true true true 3 true 125 true)
  | .vendorActsCA8715 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.vendorActsCA8715 true true true true)
  | .receiptDutyCA8734 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.receiptDutyCA8734 true ⟨2025,4,16⟩)
  | .vendorProcedureCA8735 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.vendorProcedureCA8735 125 true)
  | .receiptsCA9253 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.receiptsCA9253 true true)
  | .booksCA9254 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.booksCA9254 true true true)
  | .dmvInquiryCA9256 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.dmvInquiryCA9256 true true)
  | .transferWithScheduleCA9301 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.transferWithScheduleCA9301 15000 125)
  | .refundFirstCA9303 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.refundFirstCA9303 125 125)
  | .useOffenseCA9351 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.useOffenseCA9351 true true true true true)
  | .reportsCA9352 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.reportsCA9352 125)
  | .falseReturnCA9353 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.falseReturnCA9353 true true true)
  | .residualCA9354 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.residualCA9354 true false)
  | .supersedeCA9405 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.supersedeCA9405 true true)
  | .contractorCA9410 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.contractorCA9410 true true)
  | .agreementCA9411 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.agreementCA9411 true true true)
  | .refundLaterCA9425 => interpretationOf library recordedFuelFrom8603Code recordedFuelFrom8603Plan
      .recordedFuelFrom8603 .recordedFuelFrom8603 recordedFuelFrom8603_every_paragraph (.refundLaterCA9425 true true)
  | .reserveCA9432 => interpretationOf library recordedFuelFrom9432Code recordedFuelFrom9432Plan
      .recordedFuelFrom9432 .recordedFuelFrom9432 recordedFuelFrom9432_every_paragraph (.reserveCA9432 125 125 125 125)
  | .administrationCA9433 => interpretationOf library recordedFuelFrom9432Code recordedFuelFrom9432Plan
      .recordedFuelFrom9432 .recordedFuelFrom9432 recordedFuelFrom9432_every_paragraph (.administrationCA9433 125 125)
  | .valleyCA9502_5 => interpretationOf library recordedFuelFrom9432Code recordedFuelFrom9432Plan
      .recordedFuelFrom9432 .recordedFuelFrom9432 recordedFuelFrom9432_every_paragraph (.valleyCA9502_5 true 125 3 15000 125)
  | .countyTransfersCA9505 => interpretationOf library recordedFuelFrom9432Code recordedFuelFrom9432Plan
      .recordedFuelFrom9432 .recordedFuelFrom9432 recordedFuelFrom9432_every_paragraph (.countyTransfersCA9505 125 15000 3 125 true)
  | .ordinanceCA9506 => interpretationOf library recordedFuelFrom9432Code recordedFuelFrom9432Plan
      .recordedFuelFrom9432 .recordedFuelFrom9432 recordedFuelFrom9432_every_paragraph (.ordinanceCA9506 true true)

def catalog : List Code := [
  .alcoholBlendCA7318, .roadCA7319, .industrialCA7322, .licensedIndustrialCA7323, .vehicleCA7325,
  .coveredCA7326, .poweredHighwayCA7327, .poweredTrainCA7328, .fuelPersonCA7329, .operatorCA7331,
  .positionCA7332, .mechanismCA7333, .operatorCA7334, .refineryClassCA7335, .removedCA7336,
  .productionCA7339_1, .terminalClassCA7339, .operatorCA7340, .railOperatorCA7342, .vesselClassCA7343,
  .vesselOperatorCA7344, .taxPaidCA7345, .atRackCA7362, .contextCA7385, .aircraftCA7386,
  .jetFuelCA7387, .jetDealerCA7388, .jetTankCA7390, .jetUseCA7391, .permitFirstCA7395,
  .issueCA7396, .toAeronauticsCA7398, .permitCA7403_1, .nontransferableCA7453, .industryCA7460,
  .carrierCA7470, .serviceCA7493, .permitCauseCA7505, .showCauseCA7507, .opportunityCA7508,
  .remainingStockCA7509, .restorePermitCA7510, .revokedCA7511, .listAgentsCA7520, .personnelCA8252,
  .booksCA8253, .receiptsCA8301, .inspectionCA8303, .underOathCA8304, .transportCA8352_2,
  .appropriationCA8352, .reportCostCA8352_9, .monthlyCA8353, .advanceCA8359, .expensesCA8360,
  .licenseOffenseCA8403, .definitionsCA8500, .regionalRateCA8502, .countyCA8505, .contractCA8506,
  .twoTransfersCA8508, .expenseCA8509, .sponsorCA8510, .oversightCA8511, .amendPlanCA8512,
  .issuanceCA8515, .interestCA8517, .earlyRedemptionCA8518, .paymentCA8519, .deliveryCA8522,
  .bondFundCA8523, .investmentCA8526, .vehiclesCA8603, .personCA8606, .usesCA8607,
  .saleCA8611, .tankCA8612, .naturalCA8613, .standardCA8615, .interstateCA8619,
  .forestCA8653_1, .offRoadCA8653, .interstateRuleCA8691, .permitCA8701, .userIssuanceCA8703,
  .revokeUserCA8704, .unlawfulUserCA8705, .impoundCA8706, .restorePermitCA8707, .permitCA8711,
  .vendorIssuanceCA8713, .vendorRevocationCA8714, .vendorActsCA8715, .receiptDutyCA8734, .vendorProcedureCA8735,
  .receiptsCA9253, .booksCA9254, .dmvInquiryCA9256, .transferWithScheduleCA9301, .refundFirstCA9303,
  .useOffenseCA9351, .reportsCA9352, .falseReturnCA9353, .residualCA9354, .supersedeCA9405,
  .contractorCA9410, .agreementCA9411, .refundLaterCA9425, .reserveCA9432, .administrationCA9433,
  .valleyCA9502_5, .countyTransfersCA9505, .ordinanceCA9506]
end TaxLaw.SingleDecisionsRecordedFuelFrom7318Law

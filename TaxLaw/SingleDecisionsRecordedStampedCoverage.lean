import TaxLaw.SingleDecisionsRecordedStampedRules
namespace TaxLaw.SingleDecisionsRecordedStampedLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedStampedCode : RecordedStampedQuestion → Code
  | .unpaidCA30005 .. => .unpaidCA30005
  | .saleCA30006 .. => .saleCA30006
  | .useCA30009 .. => .useCA30009
  | .personCA30010 .. => .personCA30010
  | .dealerCA30012 .. => .dealerCA30012
  | .unitCA30015 .. => .unitCA30015
  | .basisCA30017 .. => .basisCA30017
  | .importerCA30019 .. => .importerCA30019
  | .presumedCA30109 .. => .presumedCA30109
  | .exemptionClaimCA30110 .. => .exemptionClaimCA30110
  | .supplementCA30125 .. => .supplementCA30125
  | .annualCA30126 .. => .annualCA30126
  | .inventoryCA30129 .. => .inventoryCA30129
  | .amendCA30130 .. => .amendCA30130
  | .trustCA30131_3 .. => .trustCA30131_3
  | .annualCA30131_5 .. => .annualCA30131_5
  | .inventoryCA30131_6 .. => .inventoryCA30131_6
  | .paymentCA30161 .. => .paymentCA30161
  | .machineCA30164 .. => .machineCA30164
  | .alternativeCA30165 .. => .alternativeCA30165
  | .paidCA30166 .. => .paidCA30166
  | .marginCA30167 .. => .marginCA30167
  | .signatoryCA30169 .. => .signatoryCA30169
  | .maySuspendCA30170 .. => .maySuspendCA30170
  | .additionCA30171 .. => .additionCA30171
  | .determineCA30173 .. => .determineCA30173
  | .unusedCA30176 .. => .unusedCA30176
  | .damagedCA30177 .. => .damagedCA30177
  | .exportPeriodCA30178_1 .. => .exportPeriodCA30178_1
  | .exceptionCA30180 .. => .exceptionCA30180
  | .documentationCA30431 .. => .documentationCA30431
  | .documentationCA30432 .. => .documentationCA30432
  | .recoverCA30438 .. => .recoverCA30438
  | .findingCA30439 .. => .findingCA30439
  | .suitCA30440 .. => .suitCA30440
  | .depositCA30441 .. => .depositCA30441

theorem recordedStamped_every_paragraph (x : RecordedStampedQuestion) :
    coveredRows (recordedStampedPlan x) (recordedStampedCode x).words ∧
    consequence ⟨recordedStampedCode x,some true,.recordedStamped x⟩ = .effect (.recordedStamped (decidePlan (recordedStampedPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedStampedFrom30442Code : RecordedStampedFrom30442Question → Code
  | .actionCA30442 .. => .actionCA30442
  | .serveCA30443 .. => .serveCA30443
  | .answerCA30444 .. => .answerCA30444
  | .defaultCA30445 .. => .defaultCA30445
  | .hearingCA30446 .. => .hearingCA30446
  | .standingCA30447 .. => .standingCA30447
  | .recordsCA30453 .. => .recordsCA30453
  | .reportCA30471 .. => .reportCA30471
  | .fraudulentCA30472 .. => .fraudulentCA30472
  | .machineCA30476 .. => .machineCA30476
  | .generalCA30477 .. => .generalCA30477
  | .purchasesCA30478 .. => .purchasesCA30478
  | .revokeSalesPermitsCA30479 .. => .revokeSalesPermitsCA30479
  | .limitationCA30481 .. => .limitationCA30481
  | .holdUS5311 .. => .holdUS5311
  | .brewerUseUS5411 .. => .brewerUseUS5411
  | .markRequirementUS5412 .. => .markRequirementUS5412
  | .bulkBeerUS5418 .. => .bulkBeerUS5418
  | .dealerLabelUS5675 .. => .dealerLabelUS5675
  | .individualDutyUS5690 .. => .individualDutyUS5690
  | .drawbackUS5706 .. => .drawbackUS5706
  | .localRightsUS5734 .. => .localRightsUS5734
  | .markFraudUS5752 .. => .markFraudUS5752
  | .domesticSaleBarUS5753 .. => .domesticSaleBarUS5753
  | .hopeTitleCA31000 .. => .hopeTitleCA31000
  | .wineRegulationUS5045 .. => .wineRegulationUS5045
  | .registerDealerUS5124 .. => .registerDealerUS5124
  | .registrationInfoUS5172 .. => .registrationInfoUS5172
  | .dealerReferralUS5182 .. => .dealerReferralUS5182
  | .termsCA32002 .. => .termsCA32002
  | .definedTaxCA32004 .. => .definedTaxCA32004
  | .passingThroughCA32051 .. => .passingThroughCA32051

theorem recordedStampedFrom30442_every_paragraph (x : RecordedStampedFrom30442Question) :
    coveredRows (recordedStampedFrom30442Plan x) (recordedStampedFrom30442Code x).words ∧
    consequence ⟨recordedStampedFrom30442Code x,some true,.recordedStampedFrom30442 x⟩ = .effect (.recordedStampedFrom30442 (decidePlan (recordedStampedFrom30442Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedSurchargesCode : RecordedSurchargesQuestion → Code
  | .externalCA43002 .. => .externalCA43002
  | .agencyCA43010_1 .. => .agencyCA43010_1
  | .agencyCA43010 .. => .agencyCA43010
  | .directorCA43011_1 .. => .directorCA43011_1
  | .directorCA43011 .. => .directorCA43011
  | .registerCA43101 .. => .registerCA43101
  | .omissionsCA43602 .. => .omissionsCA43602
  | .ordinaryCA43605 .. => .ordinaryCA43605
  | .felonyCA43606 .. => .felonyCA43606
  | .definitionCA43801 .. => .definitionCA43801
  | .meaningCA44002 .. => .meaningCA44002
  | .registerCA44004 .. => .registerCA44004
  | .insteadCA44006 .. => .insteadCA44006
  | .externalCA45002 .. => .externalCA45002
  | .solidCA45051 .. => .solidCA45051
  | .registerCA45101 .. => .registerCA45101
  | .omissionsCA45951 .. => .omissionsCA45951
  | .ordinaryCA45954 .. => .ordinaryCA45954
  | .felonyCA45955 .. => .felonyCA45955
  | .prosecuteCA45956 .. => .prosecuteCA45956
  | .proprietaryCA45982 .. => .proprietaryCA45982
  | .includedCA55002 .. => .includedCA55002
  | .refusalCA55361 .. => .refusalCA55361
  | .residualCA55364 .. => .residualCA55364
  | .periodCA55365 .. => .periodCA55365
  | .previousCA46005 .. => .previousCA46005
  | .bargeCA46007 .. => .bargeCA46007
  | .barrelsCA46008 .. => .barrelsCA46008
  | .crudeCA46010 .. => .crudeCA46010
  | .subjectCA46013 .. => .subjectCA46013
  | .terminalCA46017 .. => .terminalCA46017
  | .personsCA46020 .. => .personsCA46020
  | .productCA46021 .. => .productCA46021
  | .pipelineCA46022 .. => .pipelineCA46022
  | .refineryCA46023 .. => .refineryCA46023
  | .shipmentCA46025 .. => .shipmentCA46025

theorem recordedSurcharges_every_paragraph (x : RecordedSurchargesQuestion) :
    coveredRows (recordedSurchargesPlan x) (recordedSurchargesCode x).words ∧
    consequence ⟨recordedSurchargesCode x,some true,.recordedSurcharges x⟩ = .effect (.recordedSurcharges (decidePlan (recordedSurchargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .unpaidCA30005 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.unpaidCA30005 true)
  | .saleCA30006 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.saleCA30006 true true true)
  | .useCA30009 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.useCA30009 true false)
  | .personCA30010 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.personCA30010 true true true)
  | .dealerCA30012 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.dealerCA30012 true true true)
  | .unitCA30015 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.unitCA30015 true false)
  | .basisCA30017 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.basisCA30017 125 3 125)
  | .importerCA30019 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.importerCA30019 true true true)
  | .presumedCA30109 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.presumedCA30109 true true true true true)
  | .exemptionClaimCA30110 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.exemptionClaimCA30110 true true)
  | .supplementCA30125 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.supplementCA30125 true true true 125)
  | .annualCA30126 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.annualCA30126 2025)
  | .inventoryCA30129 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.inventoryCA30129 true ⟨2025,4,16⟩ 125)
  | .amendCA30130 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.amendCA30130 true 125 125 125 125)
  | .trustCA30131_3 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.trustCA30131_3 15000 125 15000 125)
  | .annualCA30131_5 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.annualCA30131_5 2025)
  | .inventoryCA30131_6 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.inventoryCA30131_6 true ⟨2025,4,16⟩ 125)
  | .paymentCA30161 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.paymentCA30161 true true true)
  | .machineCA30164 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.machineCA30164 true false)
  | .alternativeCA30165 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.alternativeCA30165 true true)
  | .paidCA30166 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.paidCA30166 true 125 15000 true)
  | .marginCA30167 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.marginCA30167 true true 15000 15000 125 125)
  | .signatoryCA30169 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.signatoryCA30169 true false)
  | .maySuspendCA30170 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.maySuspendCA30170 true true true true)
  | .additionCA30171 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.additionCA30171 true 15000 15000)
  | .determineCA30173 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.determineCA30173 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true true 125 125 125)
  | .unusedCA30176 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.unusedCA30176 125 3)
  | .damagedCA30177 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.damagedCA30177 true true true true true 125 3)
  | .exportPeriodCA30178_1 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.exportPeriodCA30178_1 ⟨2025,4,16⟩)
  | .exceptionCA30180 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.exceptionCA30180 true 125 125)
  | .documentationCA30431 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.documentationCA30431 true 125 15000 true)
  | .documentationCA30432 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.documentationCA30432 true 125 15000 true)
  | .recoverCA30438 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.recoverCA30438 (some ⟨2025,4,16⟩) (some ⟨2025,4,16⟩) (some ⟨2025,4,16⟩) true)
  | .findingCA30439 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.findingCA30439 true (some ⟨2025,4,16⟩))
  | .suitCA30440 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.suitCA30440 ⟨2025,4,16⟩)
  | .depositCA30441 => interpretationOf library recordedStampedCode recordedStampedPlan
      .recordedStamped .recordedStamped recordedStamped_every_paragraph (.depositCA30441 true 3 true true)
  | .actionCA30442 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.actionCA30442 true true "Oak County")
  | .serveCA30443 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.serveCA30443 true true true true)
  | .answerCA30444 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.answerCA30444 ⟨2025,4,16⟩)
  | .defaultCA30445 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.defaultCA30445 true ⟨2025,4,16⟩ true)
  | .hearingCA30446 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.hearingCA30446 true ⟨2025,4,16⟩)
  | .standingCA30447 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.standingCA30447 true true true)
  | .recordsCA30453 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.recordsCA30453 true true true)
  | .reportCA30471 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.reportCA30471 true 3)
  | .fraudulentCA30472 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.fraudulentCA30472 true true true)
  | .machineCA30476 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.machineCA30476 true true true)
  | .generalCA30477 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.generalCA30477 true false)
  | .purchasesCA30478 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.purchasesCA30478 true true false)
  | .revokeSalesPermitsCA30479 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.revokeSalesPermitsCA30479 true true ⟨2025,4,16⟩)
  | .limitationCA30481 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.limitationCA30481 ⟨2025,4,16⟩)
  | .holdUS5311 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.holdUS5311 true true 125 true)
  | .brewerUseUS5411 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.brewerUseUS5411 true true true)
  | .markRequirementUS5412 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.markRequirementUS5412 true true false)
  | .bulkBeerUS5418 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.bulkBeerUS5418 true ⟨2025,4,16⟩)
  | .dealerLabelUS5675 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.dealerLabelUS5675 true true 125)
  | .individualDutyUS5690 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.individualDutyUS5690 true true)
  | .drawbackUS5706 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.drawbackUS5706 true true 15000)
  | .localRightsUS5734 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.localRightsUS5734 true)
  | .markFraudUS5752 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.markFraudUS5752 true true)
  | .domesticSaleBarUS5753 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.domesticSaleBarUS5753 true 125 15000 125)
  | .hopeTitleCA31000 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.hopeTitleCA31000 true)
  | .wineRegulationUS5045 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.wineRegulationUS5045 true)
  | .registerDealerUS5124 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.registerDealerUS5124 true true)
  | .registrationInfoUS5172 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.registrationInfoUS5172 true true true)
  | .dealerReferralUS5182 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.dealerReferralUS5182 true)
  | .termsCA32002 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.termsCA32002 true)
  | .definedTaxCA32004 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.definedTaxCA32004 125)
  | .passingThroughCA32051 => interpretationOf library recordedStampedFrom30442Code recordedStampedFrom30442Plan
      .recordedStampedFrom30442 .recordedStampedFrom30442 recordedStampedFrom30442_every_paragraph (.passingThroughCA32051 true true true)
  | .externalCA43002 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.externalCA43002 true false)
  | .agencyCA43010_1 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.agencyCA43010_1 125)
  | .agencyCA43010 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.agencyCA43010 125)
  | .directorCA43011_1 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.directorCA43011_1 125)
  | .directorCA43011 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.directorCA43011 125)
  | .registerCA43101 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.registerCA43101 true true)
  | .omissionsCA43602 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.omissionsCA43602 125)
  | .ordinaryCA43605 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.ordinaryCA43605 true true)
  | .felonyCA43606 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.felonyCA43606 true true)
  | .definitionCA43801 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.definitionCA43801 true)
  | .meaningCA44002 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.meaningCA44002 true false)
  | .registerCA44004 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.registerCA44004 true true)
  | .insteadCA44006 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.insteadCA44006 true ⟨2025,4,16⟩ true)
  | .externalCA45002 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.externalCA45002 true false)
  | .solidCA45051 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.solidCA45051 ⟨2025,4,16⟩ true true 125)
  | .registerCA45101 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.registerCA45101 true true)
  | .omissionsCA45951 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.omissionsCA45951 125)
  | .ordinaryCA45954 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.ordinaryCA45954 true true)
  | .felonyCA45955 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.felonyCA45955 true true)
  | .prosecuteCA45956 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.prosecuteCA45956 ⟨2025,4,16⟩)
  | .proprietaryCA45982 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.proprietaryCA45982 true true true true true)
  | .includedCA55002 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.includedCA55002 true true true)
  | .refusalCA55361 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.refusalCA55361 125)
  | .residualCA55364 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.residualCA55364 true true)
  | .periodCA55365 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.periodCA55365 ⟨2025,4,16⟩)
  | .previousCA46005 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.previousCA46005 true true)
  | .bargeCA46007 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.bargeCA46007 true false)
  | .barrelsCA46008 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.barrelsCA46008 125)
  | .crudeCA46010 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.crudeCA46010 true true true)
  | .subjectCA46013 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.subjectCA46013 true true)
  | .terminalCA46017 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.terminalCA46017 true true true)
  | .personsCA46020 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.personsCA46020 true true)
  | .productCA46021 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.productCA46021 true true 500)
  | .pipelineCA46022 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.pipelineCA46022 true true)
  | .refineryCA46023 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.refineryCA46023 true true)
  | .shipmentCA46025 => interpretationOf library recordedSurchargesCode recordedSurchargesPlan
      .recordedSurcharges .recordedSurcharges recordedSurcharges_every_paragraph (.shipmentCA46025 true false)

def catalog : List Code := [
  .unpaidCA30005, .saleCA30006, .useCA30009, .personCA30010, .dealerCA30012,
  .unitCA30015, .basisCA30017, .importerCA30019, .presumedCA30109, .exemptionClaimCA30110,
  .supplementCA30125, .annualCA30126, .inventoryCA30129, .amendCA30130, .trustCA30131_3,
  .annualCA30131_5, .inventoryCA30131_6, .paymentCA30161, .machineCA30164, .alternativeCA30165,
  .paidCA30166, .marginCA30167, .signatoryCA30169, .maySuspendCA30170, .additionCA30171,
  .determineCA30173, .unusedCA30176, .damagedCA30177, .exportPeriodCA30178_1, .exceptionCA30180,
  .documentationCA30431, .documentationCA30432, .recoverCA30438, .findingCA30439, .suitCA30440,
  .depositCA30441, .actionCA30442, .serveCA30443, .answerCA30444, .defaultCA30445,
  .hearingCA30446, .standingCA30447, .recordsCA30453, .reportCA30471, .fraudulentCA30472,
  .machineCA30476, .generalCA30477, .purchasesCA30478, .revokeSalesPermitsCA30479, .limitationCA30481,
  .holdUS5311, .brewerUseUS5411, .markRequirementUS5412, .bulkBeerUS5418, .dealerLabelUS5675,
  .individualDutyUS5690, .drawbackUS5706, .localRightsUS5734, .markFraudUS5752, .domesticSaleBarUS5753,
  .hopeTitleCA31000, .wineRegulationUS5045, .registerDealerUS5124, .registrationInfoUS5172, .dealerReferralUS5182,
  .termsCA32002, .definedTaxCA32004, .passingThroughCA32051, .externalCA43002, .agencyCA43010_1,
  .agencyCA43010, .directorCA43011_1, .directorCA43011, .registerCA43101, .omissionsCA43602,
  .ordinaryCA43605, .felonyCA43606, .definitionCA43801, .meaningCA44002, .registerCA44004,
  .insteadCA44006, .externalCA45002, .solidCA45051, .registerCA45101, .omissionsCA45951,
  .ordinaryCA45954, .felonyCA45955, .prosecuteCA45956, .proprietaryCA45982, .includedCA55002,
  .refusalCA55361, .residualCA55364, .periodCA55365, .previousCA46005, .bargeCA46007,
  .barrelsCA46008, .crudeCA46010, .subjectCA46013, .terminalCA46017, .personsCA46020,
  .productCA46021, .pipelineCA46022, .refineryCA46023, .shipmentCA46025]
end TaxLaw.SingleDecisionsRecordedStampedLaw

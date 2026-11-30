import TaxLaw.SingleDecisionsRecordedCollectionRules
namespace TaxLaw.SingleDecisionsRecordedCollectionLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedCollectionCode : RecordedCollectionQuestion → Code
  | .serviceCA11475 .. => .serviceCA11475
  | .enforceCA11524 .. => .enforceCA11524
  | .clearanceCA38563 .. => .clearanceCA38563
  | .enforceCA38564 .. => .enforceCA38564
  | .enforceCA46454 .. => .enforceCA46454
  | .enforceCA60474 .. => .enforceCA60474
  | .securityDepositCA7916 .. => .securityDepositCA7916
  | .notifyCA7956 .. => .notifyCA7956
  | .identifyCA7957 .. => .identifyCA7957
  | .accelerateCA7958 .. => .accelerateCA7958
  | .enforceCA9024 .. => .enforceCA9024
  | .noInjunctionCA11571 .. => .noInjunctionCA11571
  | .assignmentCA11577 .. => .assignmentCA11577
  | .specificGroundsCA30363 .. => .specificGroundsCA30363
  | .assignmentCA30407 .. => .assignmentCA30407
  | .noInjunctionCA32411 .. => .noInjunctionCA32411
  | .assignmentCA32418 .. => .assignmentCA32418
  | .noInjunctionCA38611 .. => .noInjunctionCA38611
  | .noInjunctionCA40125 .. => .noInjunctionCA40125
  | .noInjunctionCA41108 .. => .noInjunctionCA41108
  | .specificGroundsCA46503 .. => .specificGroundsCA46503
  | .invoiceCA60502_1 .. => .invoiceCA60502_1
  | .taxBusCA60502_2 .. => .taxBusCA60502_2
  | .misuseCA60503_1 .. => .misuseCA60503_1
  | .dyeCA60504 .. => .dyeCA60504
  | .payCA60505 .. => .payCA60505
  | .authenticatedCA60505_5 .. => .authenticatedCA60505_5
  | .threeYearsCA60507 .. => .threeYearsCA60507
  | .insteadCA60508 .. => .insteadCA60508
  | .insteadCA60508_3 .. => .insteadCA60508_3
  | .noInjunctionCA60541 .. => .noInjunctionCA60541
  | .agricultureCA8101_1 .. => .agricultureCA8101_1
  | .noAircraftCA8101_5 .. => .noAircraftCA8101_5
  | .boatsCA8101_7 .. => .boatsCA8101_7
  | .payCA8103 .. => .payCA8103
  | .felonyCA8103_5 .. => .felonyCA8103_5

theorem recordedCollection_every_paragraph (x : RecordedCollectionQuestion) :
    coveredRows (recordedCollectionPlan x) (recordedCollectionCode x).words ∧
    consequence ⟨recordedCollectionCode x,some true,.recordedCollection x⟩ = .effect (.recordedCollection (decidePlan (recordedCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedCollectionFrom8104Code : RecordedCollectionFrom8104Question → Code
  | .inspectCA8104 .. => .inspectCA8104
  | .extendCA8104_5 .. => .extendCA8104_5
  | .threeYearsCA8105 .. => .threeYearsCA8105
  | .insteadCA8106 .. => .insteadCA8106
  | .lossCA8107 .. => .lossCA8107
  | .noInjunctionCA8146 .. => .noInjunctionCA8146
  | .assignmentCA8152 .. => .assignmentCA8152
  | .noInjunctionCA9171 .. => .noInjunctionCA9171
  | .assignmentCA9175 .. => .assignmentCA9175
  | .cigaretteReportCA30459_8 .. => .cigaretteReportCA30459_8

theorem recordedCollectionFrom8104_every_paragraph (x : RecordedCollectionFrom8104Question) :
    coveredRows (recordedCollectionFrom8104Plan x) (recordedCollectionFrom8104Code x).words ∧
    consequence ⟨recordedCollectionFrom8104Code x,some true,.recordedCollectionFrom8104 x⟩ = .effect (.recordedCollectionFrom8104 (decidePlan (recordedCollectionFrom8104Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedTradeCode : RecordedTradeQuestion → Code
  | .surtaxFundCA32230 .. => .surtaxFundCA32230
  | .booksCA32453 .. => .booksCA32453
  | .primaryFundCA32501 .. => .primaryFundCA32501
  | .transferCA32502 .. => .transferCA32502
  | .specifiedCA32551 .. => .specifiedCA32551
  | .divertCA32553 .. => .divertCA32553
  | .otherCA32554 .. => .otherCA32554
  | .felonyCA32555 .. => .felonyCA32555
  | .unpaidCA32557 .. => .unpaidCA32557
  | .connectionsCA35002 .. => .connectionsCA35002
  | .carrierSavedCA6012_5 .. => .carrierSavedCA6012_5
  | .wheelsCA6022 .. => .wheelsCA6022
  | .affidavitCA6388_3 .. => .affidavitCA6388_3
  | .advertiseCA6205 .. => .advertiseCA6205
  | .criminalCA6207 .. => .criminalCA6207
  | .registerCA6226 .. => .registerCA6226
  | .import1941CA6246 .. => .import1941CA6246
  | .localNumberCA6066_4 .. => .localNumberCA6066_4
  | .warnedCA6066_5 .. => .warnedCA6066_5
  | .movedCA6068 .. => .movedCA6068
  | .againCA6069 .. => .againCA6069
  | .illicitCA6071 .. => .illicitCA6071
  | .inactiveSupportCA6160 .. => .inactiveSupportCA6160
  | .retentionCA6164 .. => .retentionCA6164
  | .inspectionCA6166 .. => .inspectionCA6166
  | .falseRecordsUS7124 .. => .falseRecordsUS7124
  | .promotionCA7077 .. => .promotionCA7077
  | .salesLettersCA7078 .. => .salesLettersCA7078
  | .simpleCA7086 .. => .simpleCA7086
  | .appropriationCA7107 .. => .appropriationCA7107

theorem recordedTrade_every_paragraph (x : RecordedTradeQuestion) :
    coveredRows (recordedTradePlan x) (recordedTradeCode x).words ∧
    consequence ⟨recordedTradeCode x,some true,.recordedTrade x⟩ = .effect (.recordedTrade (decidePlan (recordedTradePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedProcedureCode : RecordedProcedureQuestion → Code
  | .authorityUS6202 .. => .authorityUS6202
  | .handlingUS6804 .. => .handlingUS6804
  | .timeWithdrawnUS6864 .. => .timeWithdrawnUS6864
  | .restrainingUS6904 .. => .restrainingUS6904
  | .auditorDelayCA19105 .. => .auditorDelayCA19105
  | .hardshipCA19112 .. => .hardshipCA19112
  | .auditedCA19193 .. => .auditedCA19193
  | .federalTaxUS6301 .. => .federalTaxUS6301
  | .foreignCurrencyUS6316 .. => .foreignCurrencyUS6316
  | .roundCreditOrDemandCA19256 .. => .roundCreditOrDemandCA19256
  | .report2002CA19283 .. => .report2002CA19283
  | .trustPaymentCA19289 .. => .trustPaymentCA19289
  | .calRegCA19290_1 .. => .calRegCA19290_1
  | .additionalResourcesCA19290 .. => .additionalResourcesCA19290
  | .installmentsUS6403 .. => .installmentsUS6403
  | .officerReviewUS6406 .. => .officerReviewUS6406
  | .escheatUS6408 .. => .escheatUS6408
  | .informationUS6631 .. => .informationUS6631
  | .roundingUS7504 .. => .roundingUS7504
  | .postalExpenseUS7509 .. => .postalExpenseUS7509
  | .treasurySealUS7514 .. => .treasurySealUS7514
  | .courseUS7516 .. => .courseUS7516
  | .priceLevyUS7261 .. => .priceLevyUS7261
  | .taxStillDueUS7262 .. => .taxStillDueUS7262
  | .taxableGoodsUS7268 .. => .taxableGoodsUS7268
  | .estateMaterialsUS7269 .. => .estateMaterialsUS7269
  | .fraudulentDrawbackUS7304 .. => .fraudulentDrawbackUS7304
  | .seizureUS7321 .. => .seizureUS7321
  | .custodyUS7322 .. => .custodyUS7322
  | .customsReliefUS7327 .. => .customsReliefUS7327
  | .entryRefusalsUS7342 .. => .entryRefusalsUS7342
  | .corporatePersonUS7343 .. => .corporatePersonUS7343
  | .revenueOfficerUS7344 .. => .revenueOfficerUS7344
  | .unpaidEstateUS7404 .. => .unpaidEstateUS7404
  | .suitProceedsUS7406 .. => .suitProceedsUS7406
  | .preparerProofUS7427 .. => .preparerProofUS7427

theorem recordedProcedure_every_paragraph (x : RecordedProcedureQuestion) :
    coveredRows (recordedProcedurePlan x) (recordedProcedureCode x).words ∧
    consequence ⟨recordedProcedureCode x,some true,.recordedProcedure x⟩ = .effect (.recordedProcedure (decidePlan (recordedProcedurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .serviceCA11475 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.serviceCA11475 true true true)
  | .enforceCA11524 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.enforceCA11524 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .clearanceCA38563 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.clearanceCA38563 true true)
  | .enforceCA38564 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.enforceCA38564 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .enforceCA46454 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.enforceCA46454 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .enforceCA60474 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.enforceCA60474 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .securityDepositCA7916 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.securityDepositCA7916 125 125 125 (some 125))
  | .notifyCA7956 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.notifyCA7956 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩))
  | .identifyCA7957 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.identifyCA7957 true true true)
  | .accelerateCA7958 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.accelerateCA7958 ⟨2025,4,16⟩ 125 125)
  | .enforceCA9024 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.enforceCA9024 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .noInjunctionCA11571 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.noInjunctionCA11571 true true)
  | .assignmentCA11577 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.assignmentCA11577 true true true)
  | .specificGroundsCA30363 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.specificGroundsCA30363 true true)
  | .assignmentCA30407 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.assignmentCA30407 true true true)
  | .noInjunctionCA32411 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.noInjunctionCA32411 true true)
  | .assignmentCA32418 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.assignmentCA32418 true true true)
  | .noInjunctionCA38611 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.noInjunctionCA38611 true true)
  | .noInjunctionCA40125 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.noInjunctionCA40125 true true)
  | .noInjunctionCA41108 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.noInjunctionCA41108 true true)
  | .specificGroundsCA46503 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.specificGroundsCA46503 true true)
  | .invoiceCA60502_1 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.invoiceCA60502_1 true true)
  | .taxBusCA60502_2 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.taxBusCA60502_2 125)
  | .misuseCA60503_1 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.misuseCA60503_1 true true 15000 125 125)
  | .dyeCA60504 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.dyeCA60504 true false)
  | .payCA60505 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.payCA60505 true true true true 15000)
  | .authenticatedCA60505_5 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.authenticatedCA60505_5 true true)
  | .threeYearsCA60507 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.threeYearsCA60507 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) ⟨2025,4,16⟩)
  | .insteadCA60508 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.insteadCA60508 true true true 125)
  | .insteadCA60508_3 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.insteadCA60508_3 true true true 125)
  | .noInjunctionCA60541 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.noInjunctionCA60541 true true)
  | .agricultureCA8101_1 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.agricultureCA8101_1 true true)
  | .noAircraftCA8101_5 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.noAircraftCA8101_5 true)
  | .boatsCA8101_7 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.boatsCA8101_7 true true true)
  | .payCA8103 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.payCA8103 true true true true 15000)
  | .felonyCA8103_5 => interpretationOf library recordedCollectionCode recordedCollectionPlan
      .recordedCollection .recordedCollection recordedCollection_every_paragraph (.felonyCA8103_5 true true true)
  | .inspectCA8104 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.inspectCA8104 true true ⟨2025,4,16⟩)
  | .extendCA8104_5 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.extendCA8104_5 true true true)
  | .threeYearsCA8105 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.threeYearsCA8105 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) ⟨2025,4,16⟩)
  | .insteadCA8106 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.insteadCA8106 true true true 125)
  | .lossCA8107 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.lossCA8107 true)
  | .noInjunctionCA8146 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.noInjunctionCA8146 true true)
  | .assignmentCA8152 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.assignmentCA8152 true true true)
  | .noInjunctionCA9171 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.noInjunctionCA9171 true true)
  | .assignmentCA9175 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.assignmentCA9175 true true true)
  | .cigaretteReportCA30459_8 => interpretationOf library recordedCollectionFrom8104Code recordedCollectionFrom8104Plan
      .recordedCollectionFrom8104 .recordedCollectionFrom8104 recordedCollectionFrom8104_every_paragraph (.cigaretteReportCA30459_8 125)
  | .surtaxFundCA32230 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.surtaxFundCA32230 15000 125 125)
  | .booksCA32453 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.booksCA32453 true true)
  | .primaryFundCA32501 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.primaryFundCA32501 15000 125 125)
  | .transferCA32502 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.transferCA32502 true 125 125)
  | .specifiedCA32551 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.specifiedCA32551 true true true true)
  | .divertCA32553 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.divertCA32553 true true)
  | .otherCA32554 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.otherCA32554 true true)
  | .felonyCA32555 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.felonyCA32555 true true)
  | .unpaidCA32557 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.unpaidCA32557 true 15000 true)
  | .connectionsCA35002 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.connectionsCA35002 true true true true)
  | .carrierSavedCA6012_5 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.carrierSavedCA6012_5 true)
  | .wheelsCA6022 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.wheelsCA6022 true true)
  | .affidavitCA6388_3 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.affidavitCA6388_3 "Oak County")
  | .advertiseCA6205 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.advertiseCA6205 true)
  | .criminalCA6207 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.criminalCA6207 125)
  | .registerCA6226 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.registerCA6226 true)
  | .import1941CA6246 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.import1941CA6246 true)
  | .localNumberCA6066_4 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.localNumberCA6066_4 true)
  | .warnedCA6066_5 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.warnedCA6066_5 true)
  | .movedCA6068 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.movedCA6068 true)
  | .againCA6069 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.againCA6069 true)
  | .illicitCA6071 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.illicitCA6071 true)
  | .inactiveSupportCA6160 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.inactiveSupportCA6160 true)
  | .retentionCA6164 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.retentionCA6164 true)
  | .inspectionCA6166 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.inspectionCA6166 true)
  | .falseRecordsUS7124 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.falseRecordsUS7124 true)
  | .promotionCA7077 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.promotionCA7077 true)
  | .salesLettersCA7078 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.salesLettersCA7078 true)
  | .simpleCA7086 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.simpleCA7086 true)
  | .appropriationCA7107 => interpretationOf library recordedTradeCode recordedTradePlan
      .recordedTrade .recordedTrade recordedTrade_every_paragraph (.appropriationCA7107 2025)
  | .authorityUS6202 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.authorityUS6202 true)
  | .handlingUS6804 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.handlingUS6804 true)
  | .timeWithdrawnUS6864 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.timeWithdrawnUS6864 true)
  | .restrainingUS6904 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.restrainingUS6904 true)
  | .auditorDelayCA19105 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.auditorDelayCA19105 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .hardshipCA19112 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.hardshipCA19112 true true true)
  | .auditedCA19193 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.auditedCA19193 true)
  | .federalTaxUS6301 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.federalTaxUS6301 true)
  | .foreignCurrencyUS6316 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.foreignCurrencyUS6316 true)
  | .roundCreditOrDemandCA19256 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.roundCreditOrDemandCA19256 15000)
  | .report2002CA19283 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.report2002CA19283 ⟨2025,4,16⟩)
  | .trustPaymentCA19289 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.trustPaymentCA19289 125)
  | .calRegCA19290_1 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.calRegCA19290_1 true)
  | .additionalResourcesCA19290 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.additionalResourcesCA19290 true)
  | .installmentsUS6403 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.installmentsUS6403 125 125 15000 15000)
  | .officerReviewUS6406 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.officerReviewUS6406 true true false)
  | .escheatUS6408 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.escheatUS6408 true)
  | .informationUS6631 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.informationUS6631 true)
  | .roundingUS7504 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.roundingUS7504 true 15000)
  | .postalExpenseUS7509 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.postalExpenseUS7509 15000)
  | .treasurySealUS7514 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.treasurySealUS7514 true false)
  | .courseUS7516 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.courseUS7516 true true 15000)
  | .priceLevyUS7261 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.priceLevyUS7261 true)
  | .taxStillDueUS7262 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.taxStillDueUS7262 true 125)
  | .taxableGoodsUS7268 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.taxableGoodsUS7268 true 15000)
  | .estateMaterialsUS7269 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.estateMaterialsUS7269 true)
  | .fraudulentDrawbackUS7304 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.fraudulentDrawbackUS7304 125 true)
  | .seizureUS7321 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.seizureUS7321 true)
  | .custodyUS7322 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.custodyUS7322 true)
  | .customsReliefUS7327 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.customsReliefUS7327 true)
  | .entryRefusalsUS7342 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.entryRefusalsUS7342 125)
  | .corporatePersonUS7343 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.corporatePersonUS7343 true true true)
  | .revenueOfficerUS7344 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.revenueOfficerUS7344 true)
  | .unpaidEstateUS7404 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.unpaidEstateUS7404 true)
  | .suitProceedsUS7406 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.suitProceedsUS7406 15000)
  | .preparerProofUS7427 => interpretationOf library recordedProcedureCode recordedProcedurePlan
      .recordedProcedure .recordedProcedure recordedProcedure_every_paragraph (.preparerProofUS7427 true)

def catalog : List Code := [
  .serviceCA11475, .enforceCA11524, .clearanceCA38563, .enforceCA38564, .enforceCA46454,
  .enforceCA60474, .securityDepositCA7916, .notifyCA7956, .identifyCA7957, .accelerateCA7958,
  .enforceCA9024, .noInjunctionCA11571, .assignmentCA11577, .specificGroundsCA30363, .assignmentCA30407,
  .noInjunctionCA32411, .assignmentCA32418, .noInjunctionCA38611, .noInjunctionCA40125, .noInjunctionCA41108,
  .specificGroundsCA46503, .invoiceCA60502_1, .taxBusCA60502_2, .misuseCA60503_1, .dyeCA60504,
  .payCA60505, .authenticatedCA60505_5, .threeYearsCA60507, .insteadCA60508, .insteadCA60508_3,
  .noInjunctionCA60541, .agricultureCA8101_1, .noAircraftCA8101_5, .boatsCA8101_7, .payCA8103,
  .felonyCA8103_5, .inspectCA8104, .extendCA8104_5, .threeYearsCA8105, .insteadCA8106,
  .lossCA8107, .noInjunctionCA8146, .assignmentCA8152, .noInjunctionCA9171, .assignmentCA9175,
  .cigaretteReportCA30459_8, .surtaxFundCA32230, .booksCA32453, .primaryFundCA32501, .transferCA32502,
  .specifiedCA32551, .divertCA32553, .otherCA32554, .felonyCA32555, .unpaidCA32557,
  .connectionsCA35002, .carrierSavedCA6012_5, .wheelsCA6022, .affidavitCA6388_3, .advertiseCA6205,
  .criminalCA6207, .registerCA6226, .import1941CA6246, .localNumberCA6066_4, .warnedCA6066_5,
  .movedCA6068, .againCA6069, .illicitCA6071, .inactiveSupportCA6160, .retentionCA6164,
  .inspectionCA6166, .falseRecordsUS7124, .promotionCA7077, .salesLettersCA7078, .simpleCA7086,
  .appropriationCA7107, .authorityUS6202, .handlingUS6804, .timeWithdrawnUS6864, .restrainingUS6904,
  .auditorDelayCA19105, .hardshipCA19112, .auditedCA19193, .federalTaxUS6301, .foreignCurrencyUS6316,
  .roundCreditOrDemandCA19256, .report2002CA19283, .trustPaymentCA19289, .calRegCA19290_1, .additionalResourcesCA19290,
  .installmentsUS6403, .officerReviewUS6406, .escheatUS6408, .informationUS6631, .roundingUS7504,
  .postalExpenseUS7509, .treasurySealUS7514, .courseUS7516, .priceLevyUS7261, .taxStillDueUS7262,
  .taxableGoodsUS7268, .estateMaterialsUS7269, .fraudulentDrawbackUS7304, .seizureUS7321, .custodyUS7322,
  .customsReliefUS7327, .entryRefusalsUS7342, .corporatePersonUS7343, .revenueOfficerUS7344, .unpaidEstateUS7404,
  .suitProceedsUS7406, .preparerProofUS7427]
end TaxLaw.SingleDecisionsRecordedCollectionLaw

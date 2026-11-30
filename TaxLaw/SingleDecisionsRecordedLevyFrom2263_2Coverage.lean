import TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Rules
namespace TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedLevyFrom2263_2Code : RecordedLevyFrom2263_2Question → Code
  | .newDistrictCA2263_2 .. => .newDistrictCA2263_2
  | .replaceByVoteCA2265 .. => .replaceByVoteCA2265
  | .timberDistributionCA2266_2 .. => .timberDistributionCA2266_2
  | .baseErrorCA2267 .. => .baseErrorCA2267
  | .beyondCA2270 .. => .beyondCA2270
  | .laborCA2271_15 .. => .laborCA2271_15
  | .obligatoryPurposeCA2272 .. => .obligatoryPurposeCA2272
  | .publicLeaseCA2273_2 .. => .publicLeaseCA2273_2
  | .disasterNoteCA2275 .. => .disasterNoteCA2275
  | .incorrectRateDebtCA2276 .. => .incorrectRateDebtCA2276
  | .rateElectionCA2277 .. => .rateElectionCA2277
  | .organizationChargesCA2278 .. => .organizationChargesCA2278
  | .interest54902CA2279_1 .. => .interest54902CA2279_1
  | .municipalityCA2280_1 .. => .municipalityCA2280_1
  | .combineVoteCA2289 .. => .combineVoteCA2289
  | .organizationCA2295 .. => .organizationCA2295
  | .boundaryCA2296 .. => .boundaryCA2296
  | .carryOverCA2297 .. => .carryOverCA2297
  | .exceedCA2298 .. => .exceedCA2298
  | .impartialCA2299 .. => .impartialCA2299
  | .functionalTestCA2305 .. => .functionalTestCA2305
  | .articleEightCA2306 .. => .articleEightCA2306
  | .singleResetCA2309 .. => .singleResetCA2309
  | .rateErrorCA2325_1 .. => .rateErrorCA2325_1
  | .localReportCA2325 .. => .localReportCA2325
  | .missedFilingCA2326 .. => .missedFilingCA2326
  | .countyCA11101 .. => .countyCA11101
  | .operativeCA11104 .. => .operativeCA11104
  | .repealCA11105 .. => .repealCA11105
  | .transferCA11107 .. => .transferCA11107
  | .residenceCA11108 .. => .residenceCA11108
  | .payCountyCA11155 .. => .payCountyCA11155
  | .countySitusCA11156 .. => .countySitusCA11156
  | .countyCA11902 .. => .countyCA11902
  | .numberCA11911_1 .. => .numberCA11911_1
  | .paysCA11912 .. => .paysCA11912

theorem recordedLevyFrom2263_2_every_paragraph (x : RecordedLevyFrom2263_2Question) :
    coveredRows (recordedLevyFrom2263_2Plan x) (recordedLevyFrom2263_2Code x).words ∧
    consequence ⟨recordedLevyFrom2263_2Code x,some true,.recordedLevyFrom2263_2 x⟩ = .effect (.recordedLevyFrom2263_2 (decidePlan (recordedLevyFrom2263_2Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedLevyFrom11913Code : RecordedLevyFrom11913Question → Code
  | .mobileCA11913 .. => .mobileCA11913
  | .publicAcquisitionCA11922 .. => .publicAcquisitionCA11922
  | .reconveyCA11928 .. => .reconveyCA11928
  | .financingCA11929 .. => .financingCA11929
  | .giftCA11930 .. => .giftCA11930
  | .recordFaceCA11932 .. => .recordFaceCA11932
  | .recordingCA11933 .. => .recordingCA11933
  | .refundCA11934 .. => .refundCA11934
  | .registryUS5802 .. => .registryUS5802
  | .consistentUS5846 .. => .consistentUS5846
  | .maximaUS5871 .. => .maximaUS5871
  | .continuingCA36036 .. => .continuingCA36036
  | .fundNetCA36041 .. => .fundNetCA36041
  | .invalidityCA36043 .. => .invalidityCA36043
  | .byReferenceCA7203_2 .. => .byReferenceCA7203_2
  | .protectedHireCA7233 .. => .protectedHireCA7233
  | .boardCollectionCA7283 .. => .boardCollectionCA7283
  | .remainderCA7284_14 .. => .remainderCA7284_14
  | .endActCA7284_16 .. => .endActCA7284_16
  | .defaultLawCA75_53 .. => .defaultLawCA75_53
  | .notReimbursableCA75_66 .. => .notReimbursableCA75_66
  | .accessoryChargesCA75_72 .. => .accessoryChargesCA75_72

theorem recordedLevyFrom11913_every_paragraph (x : RecordedLevyFrom11913Question) :
    coveredRows (recordedLevyFrom11913Plan x) (recordedLevyFrom11913Code x).words ∧
    consequence ⟨recordedLevyFrom11913Code x,some true,.recordedLevyFrom11913 x⟩ = .effect (.recordedLevyFrom11913 (decidePlan (recordedLevyFrom11913Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedPropertyCollectionCode : RecordedPropertyCollectionQuestion → Code
  | .coinsCA2502 .. => .coinsCA2502
  | .eftCA2503_1 .. => .eftCA2503_1
  | .specialFundsCA2503 .. => .specialFundsCA2503
  | .bankDepositCA2507 .. => .bankDepositCA2507
  | .refundBankCA2508 .. => .refundBankCA2508
  | .warrantOrderCA2511 .. => .warrantOrderCA2511
  | .notePenaltyCA2516 .. => .notePenaltyCA2516
  | .collectAllCA2602 .. => .collectAllCA2602
  | .initialChargeCA2603 .. => .initialChargeCA2603
  | .subsequentChargeCA2604 .. => .subsequentChargeCA2604
  | .publicationCA2610 .. => .publicationCA2610
  | .thirdPartyBillCA2610_6 .. => .thirdPartyBillCA2610_6
  | .dischargeFilingCA2611_1 .. => .dischargeFilingCA2611_1
  | .orderAmountCA2611_3 .. => .orderAmountCA2611_3
  | .markDefaultCA2612 .. => .markDefaultCA2612
  | .substituteCA2612_6 .. => .substituteCA2612_6
  | .placeCA2613 .. => .placeCA2613
  | .entryOnRollCA2614 .. => .entryOnRollCA2614
  | .listsCA2614_5 .. => .listsCA2614_5
  | .ineligibilityNoticeCA2615_5 .. => .ineligibilityNoticeCA2615_5
  | .defaultDetailsCA2624 .. => .defaultDetailsCA2624
  | .auditorReportCA2628 .. => .auditorReportCA2628
  | .oathCA2629 .. => .oathCA2629
  | .creditAtFinalCA2630 .. => .creditAtFinalCA2630
  | .personalExposureCA2632 .. => .personalExposureCA2632
  | .officeSuitCA2633 .. => .officeSuitCA2633
  | .initialEvidenceCA2634 .. => .initialEvidenceCA2634
  | .delinquentRollCA2707 .. => .delinquentRollCA2707
  | .retentionBurdenCA2780 .. => .retentionBurdenCA2780
  | .identityCA2780_5 .. => .identityCA2780_5
  | .wrongStubCA2783 .. => .wrongStubCA2783
  | .remainderCA2812 .. => .remainderCA2812
  | .auditPartCA2824 .. => .auditPartCA2824
  | .eliminateCA2851 .. => .eliminateCA2851
  | .bookCA2853 .. => .bookCA2853
  | .makeAvailableCA2856 .. => .makeAvailableCA2856

theorem recordedPropertyCollection_every_paragraph (x : RecordedPropertyCollectionQuestion) :
    coveredRows (recordedPropertyCollectionPlan x) (recordedPropertyCollectionCode x).words ∧
    consequence ⟨recordedPropertyCollectionCode x,some true,.recordedPropertyCollection x⟩ = .effect (.recordedPropertyCollection (decidePlan (recordedPropertyCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .newDistrictCA2263_2 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.newDistrictCA2263_2 true true 125 15000)
  | .replaceByVoteCA2265 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.replaceByVoteCA2265 (some 125) 125)
  | .timberDistributionCA2266_2 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.timberDistributionCA2266_2 15000 125)
  | .baseErrorCA2267 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.baseErrorCA2267 true 2025 125)
  | .beyondCA2270 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.beyondCA2270 true true true true true true)
  | .laborCA2271_15 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.laborCA2271_15 ⟨2025,4,16⟩ true true true)
  | .obligatoryPurposeCA2272 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.obligatoryPurposeCA2272 "Oak County" true true)
  | .publicLeaseCA2273_2 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.publicLeaseCA2273_2 true true ⟨2025,4,16⟩ true 125 125)
  | .disasterNoteCA2275 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.disasterNoteCA2275 true true 125)
  | .incorrectRateDebtCA2276 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.incorrectRateDebtCA2276 true true 125)
  | .rateElectionCA2277 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.rateElectionCA2277 true 125)
  | .organizationChargesCA2278 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.organizationChargesCA2278 true 125)
  | .interest54902CA2279_1 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.interest54902CA2279_1 true 125 125)
  | .municipalityCA2280_1 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.municipalityCA2280_1 true true)
  | .combineVoteCA2289 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.combineVoteCA2289 true)
  | .organizationCA2295 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.organizationCA2295 true true)
  | .boundaryCA2296 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.boundaryCA2296 true false)
  | .carryOverCA2297 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.carryOverCA2297 true true 125)
  | .exceedCA2298 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.exceedCA2298 125 125)
  | .impartialCA2299 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.impartialCA2299 true 125)
  | .functionalTestCA2305 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.functionalTestCA2305 true true true)
  | .articleEightCA2306 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.articleEightCA2306 true true true true)
  | .singleResetCA2309 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.singleResetCA2309 125 2025)
  | .rateErrorCA2325_1 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.rateErrorCA2325_1 true 2025 true)
  | .localReportCA2325 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.localReportCA2325 ⟨2025,4,16⟩)
  | .missedFilingCA2326 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.missedFilingCA2326 true 125)
  | .countyCA11101 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.countyCA11101 true true 3)
  | .operativeCA11104 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.operativeCA11104 2025 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .repealCA11105 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.repealCA11105 2025 ⟨2025,4,16⟩)
  | .transferCA11107 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.transferCA11107 125 125 15000)
  | .residenceCA11108 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.residenceCA11108 "Oak County" (some "Oak County"))
  | .payCountyCA11155 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.payCountyCA11155 125 125)
  | .countySitusCA11156 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.countySitusCA11156 true "Oak County" "Oak County")
  | .countyCA11902 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.countyCA11902 true true)
  | .numberCA11911_1 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.numberCA11911_1 true true "Oak County")
  | .paysCA11912 => interpretationOf library recordedLevyFrom2263_2Code recordedLevyFrom2263_2Plan
      .recordedLevyFrom2263_2 .recordedLevyFrom2263_2 recordedLevyFrom2263_2_every_paragraph (.paysCA11912 true true true true true)
  | .mobileCA11913 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.mobileCA11913 true true)
  | .publicAcquisitionCA11922 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.publicAcquisitionCA11922 true true)
  | .reconveyCA11928 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.reconveyCA11928 true true)
  | .financingCA11929 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.financingCA11929 ⟨2025,4,16⟩ true true)
  | .giftCA11930 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.giftCA11930 true true true)
  | .recordFaceCA11932 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.recordFaceCA11932 true true true true true)
  | .recordingCA11933 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.recordingCA11933 true true true true true)
  | .refundCA11934 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.refundCA11934 true)
  | .registryUS5802 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.registryUS5802 true true)
  | .consistentUS5846 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.consistentUS5846 true true 15000)
  | .maximaUS5871 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.maximaUS5871 true)
  | .continuingCA36036 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.continuingCA36036 true true true)
  | .fundNetCA36041 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.fundNetCA36041 125 125 125)
  | .invalidityCA36043 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.invalidityCA36043 true)
  | .byReferenceCA7203_2 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.byReferenceCA7203_2 true)
  | .protectedHireCA7233 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.protectedHireCA7233 true)
  | .boardCollectionCA7283 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.boardCollectionCA7283 true)
  | .remainderCA7284_14 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.remainderCA7284_14 true)
  | .endActCA7284_16 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.endActCA7284_16 ⟨2025,4,16⟩)
  | .defaultLawCA75_53 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.defaultLawCA75_53 true)
  | .notReimbursableCA75_66 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.notReimbursableCA75_66 true)
  | .accessoryChargesCA75_72 => interpretationOf library recordedLevyFrom11913Code recordedLevyFrom11913Plan
      .recordedLevyFrom11913 .recordedLevyFrom11913 recordedLevyFrom11913_every_paragraph (.accessoryChargesCA75_72 true)
  | .coinsCA2502 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.coinsCA2502 true false)
  | .eftCA2503_1 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.eftCA2503_1 true true true)
  | .specialFundsCA2503 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.specialFundsCA2503 true true)
  | .bankDepositCA2507 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.bankDepositCA2507 true true 15000 125)
  | .refundBankCA2508 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.refundBankCA2508 true true 15000)
  | .warrantOrderCA2511 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.warrantOrderCA2511 true true 125 125 125 125)
  | .notePenaltyCA2516 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.notePenaltyCA2516 true ⟨2025,4,16⟩ 125)
  | .collectAllCA2602 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.collectAllCA2602 true 15000)
  | .initialChargeCA2603 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.initialChargeCA2603 125 125)
  | .subsequentChargeCA2604 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.subsequentChargeCA2604 true 15000 125)
  | .publicationCA2610 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.publicationCA2610 true true 125)
  | .thirdPartyBillCA2610_6 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.thirdPartyBillCA2610_6 true true)
  | .dischargeFilingCA2611_1 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.dischargeFilingCA2611_1 true true true)
  | .orderAmountCA2611_3 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.orderAmountCA2611_3 true 125 125)
  | .markDefaultCA2612 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.markDefaultCA2612 true true)
  | .substituteCA2612_6 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.substituteCA2612_6 true true true)
  | .placeCA2613 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.placeCA2613 true true true)
  | .entryOnRollCA2614 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.entryOnRollCA2614 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩))
  | .listsCA2614_5 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.listsCA2614_5 true true)
  | .ineligibilityNoticeCA2615_5 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.ineligibilityNoticeCA2615_5 true true true true true true)
  | .defaultDetailsCA2624 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.defaultDetailsCA2624 true true)
  | .auditorReportCA2628 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.auditorReportCA2628 true true true true)
  | .oathCA2629 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.oathCA2629 true true true)
  | .creditAtFinalCA2630 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.creditAtFinalCA2630 [125] [125])
  | .personalExposureCA2632 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.personalExposureCA2632 3 15000)
  | .officeSuitCA2633 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.officeSuitCA2633 true true true)
  | .initialEvidenceCA2634 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.initialEvidenceCA2634 true true false)
  | .delinquentRollCA2707 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.delinquentRollCA2707 true true true)
  | .retentionBurdenCA2780 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.retentionBurdenCA2780 true true)
  | .identityCA2780_5 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.identityCA2780_5 true true true true)
  | .wrongStubCA2783 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.wrongStubCA2783 true true true)
  | .remainderCA2812 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.remainderCA2812 125 125)
  | .auditPartCA2824 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.auditPartCA2824 true true true)
  | .eliminateCA2851 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.eliminateCA2851 true true true)
  | .bookCA2853 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.bookCA2853 true true)
  | .makeAvailableCA2856 => interpretationOf library recordedPropertyCollectionCode recordedPropertyCollectionPlan
      .recordedPropertyCollection .recordedPropertyCollection recordedPropertyCollection_every_paragraph (.makeAvailableCA2856 true true true true)

def catalog : List Code := [
  .newDistrictCA2263_2, .replaceByVoteCA2265, .timberDistributionCA2266_2, .baseErrorCA2267, .beyondCA2270,
  .laborCA2271_15, .obligatoryPurposeCA2272, .publicLeaseCA2273_2, .disasterNoteCA2275, .incorrectRateDebtCA2276,
  .rateElectionCA2277, .organizationChargesCA2278, .interest54902CA2279_1, .municipalityCA2280_1, .combineVoteCA2289,
  .organizationCA2295, .boundaryCA2296, .carryOverCA2297, .exceedCA2298, .impartialCA2299,
  .functionalTestCA2305, .articleEightCA2306, .singleResetCA2309, .rateErrorCA2325_1, .localReportCA2325,
  .missedFilingCA2326, .countyCA11101, .operativeCA11104, .repealCA11105, .transferCA11107,
  .residenceCA11108, .payCountyCA11155, .countySitusCA11156, .countyCA11902, .numberCA11911_1,
  .paysCA11912, .mobileCA11913, .publicAcquisitionCA11922, .reconveyCA11928, .financingCA11929,
  .giftCA11930, .recordFaceCA11932, .recordingCA11933, .refundCA11934, .registryUS5802,
  .consistentUS5846, .maximaUS5871, .continuingCA36036, .fundNetCA36041, .invalidityCA36043,
  .byReferenceCA7203_2, .protectedHireCA7233, .boardCollectionCA7283, .remainderCA7284_14, .endActCA7284_16,
  .defaultLawCA75_53, .notReimbursableCA75_66, .accessoryChargesCA75_72, .coinsCA2502, .eftCA2503_1,
  .specialFundsCA2503, .bankDepositCA2507, .refundBankCA2508, .warrantOrderCA2511, .notePenaltyCA2516,
  .collectAllCA2602, .initialChargeCA2603, .subsequentChargeCA2604, .publicationCA2610, .thirdPartyBillCA2610_6,
  .dischargeFilingCA2611_1, .orderAmountCA2611_3, .markDefaultCA2612, .substituteCA2612_6, .placeCA2613,
  .entryOnRollCA2614, .listsCA2614_5, .ineligibilityNoticeCA2615_5, .defaultDetailsCA2624, .auditorReportCA2628,
  .oathCA2629, .creditAtFinalCA2630, .personalExposureCA2632, .officeSuitCA2633, .initialEvidenceCA2634,
  .delinquentRollCA2707, .retentionBurdenCA2780, .identityCA2780_5, .wrongStubCA2783, .remainderCA2812,
  .auditPartCA2824, .eliminateCA2851, .bookCA2853, .makeAvailableCA2856]
end TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Law

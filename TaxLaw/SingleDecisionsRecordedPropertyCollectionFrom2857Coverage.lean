import TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Rules
namespace TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedPropertyCollectionFrom2857Code : RecordedPropertyCollectionFrom2857Question → Code
  | .securedOathCA2857 .. => .securedOathCA2857
  | .footSecuredCA2858 .. => .footSecuredCA2858
  | .delayedCA2860 .. => .delayedCA2860
  | .noCreditCA2861 .. => .noCreditCA2861
  | .proofCA2862 .. => .proofCA2862
  | .dueCA2901 .. => .dueCA2901
  | .completeCA2902 .. => .completeCA2902
  | .mustCollectCA2903 .. => .mustCollectCA2903
  | .ratesCA2905 .. => .ratesCA2905
  | .transmitCA2909_1 .. => .transmitCA2909_1
  | .onRequestCA2910_7 .. => .onRequestCA2910_7
  | .transferAuthorityCA2921_5 .. => .transferAuthorityCA2921_5
  | .dischargeCA2923 .. => .dischargeCA2923
  | .formCA2927_1 .. => .formCA2927_1
  | .annualListCA2927_2 .. => .annualListCA2927_2
  | .certifyCA2927_3 .. => .certifyCA2927_3
  | .repairCA2927_4 .. => .repairCA2927_4
  | .proofCA2927_5 .. => .proofCA2927_5
  | .partialReleaseCA2927_7 .. => .partialReleaseCA2927_7
  | .conclusiveCA2928_1 .. => .conclusiveCA2928_1
  | .priorRollRetentionCA2928 .. => .priorRollRetentionCA2928
  | .inventoryCA2952 .. => .inventoryCA2952
  | .alternativeCA2953_1 .. => .alternativeCA2953_1
  | .priorityCA2956 .. => .priorityCA2956
  | .saleNoticeCA2957 .. => .saleNoticeCA2957
  | .priorRedemptionCA2959 .. => .priorRedemptionCA2959
  | .titleCA2960 .. => .titleCA2960
  | .excessCA2961 .. => .excessCA2961
  | .leftoverCA2962 .. => .leftoverCA2962
  | .outerDeadlineCA2963 .. => .outerDeadlineCA2963
  | .movedCA3002 .. => .movedCA3002
  | .civilCollectionCA3003 .. => .civilCollectionCA3003
  | .suitEvidenceCA3004 .. => .suitEvidenceCA3004
  | .serviceCostsCA3005 .. => .serviceCostsCA3005
  | .suitPeriodCA3007 .. => .suitPeriodCA3007
  | .amountCA3102 .. => .amountCA3102

theorem recordedPropertyCollectionFrom2857_every_paragraph (x : RecordedPropertyCollectionFrom2857Question) :
    coveredRows (recordedPropertyCollectionFrom2857Plan x) (recordedPropertyCollectionFrom2857Code x).words ∧
    consequence ⟨recordedPropertyCollectionFrom2857Code x,some true,.recordedPropertyCollectionFrom2857 x⟩ = .effect (.recordedPropertyCollectionFrom2857 (decidePlan (recordedPropertyCollectionFrom2857Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedPropertyCollectionFrom3104_5Code : RecordedPropertyCollectionFrom3104_5Question → Code
  | .enforcementChargeCA3104_5 .. => .enforcementChargeCA3104_5
  | .renewCA3105 .. => .renewCA3105
  | .executionCA3106 .. => .executionCA3106
  | .postponedSaleCA3201 .. => .postponedSaleCA3201
  | .warrantEquivalentCA3202 .. => .warrantEquivalentCA3202
  | .advanceCA3203 .. => .advanceCA3203
  | .feesToLienCA3204 .. => .feesToLienCA3204

theorem recordedPropertyCollectionFrom3104_5_every_paragraph (x : RecordedPropertyCollectionFrom3104_5Question) :
    coveredRows (recordedPropertyCollectionFrom3104_5Plan x) (recordedPropertyCollectionFrom3104_5Code x).words ∧
    consequence ⟨recordedPropertyCollectionFrom3104_5Code x,some true,.recordedPropertyCollectionFrom3104_5 x⟩ = .effect (.recordedPropertyCollectionFrom3104_5 (decidePlan (recordedPropertyCollectionFrom3104_5Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedTaxSaleCode : RecordedTaxSaleQuestion → Code
  | .postingsCA3353 .. => .postingsCA3353
  | .publicationContractCA3383 .. => .publicationContractCA3383
  | .mayOrderCA3384 .. => .mayOrderCA3384
  | .incorrectCA3438 .. => .incorrectCA3438
  | .enterRollCA3439 .. => .enterRollCA3439
  | .giveListCA3442 .. => .giveListCA3442
  | .notifyAssessorCA3443 .. => .notifyAssessorCA3443
  | .alternativeCA3443_5 .. => .alternativeCA3443_5
  | .originalVoidCA3444 .. => .originalVoidCA3444
  | .formPaymentCA3451 .. => .formPaymentCA3451
  | .dishonorCA3455 .. => .dishonorCA3455
  | .descriptionByCA3691_3 .. => .descriptionByCA3691_3
  | .creditSaleCA3693_1 .. => .creditSaleCA3693_1
  | .necessaryCA3694 .. => .necessaryCA3694
  | .removeParcelCA3698_8 .. => .removeParcelCA3698_8
  | .lateResolutionCA3699 .. => .lateResolutionCA3699
  | .copyPublicationCA3700 .. => .copyPublicationCA3700
  | .stateCopyCA3700_5 .. => .stateCopyCA3700_5
  | .publicBidderCA3705 .. => .publicBidderCA3705
  | .deliveredCA3708_1 .. => .deliveredCA3708_1
  | .executeCA3708 .. => .executeCA3708
  | .clericalCA3708_5 .. => .clericalCA3708_5
  | .conclusiveCA3711 .. => .conclusiveCA3711
  | .rankOfDeedsCA3713 .. => .rankOfDeedsCA3713
  | .trustCA3719 .. => .trustCA3719
  | .claimBasisCA3721 .. => .claimBasisCA3721
  | .stayShareCA3723 .. => .stayShareCA3723
  | .defendCA3726 .. => .defendCA3726
  | .quietBuyerCA3727 .. => .quietBuyerCA3727
  | .agreementTaxCA3771 .. => .agreementTaxCA3771
  | .trusteeCA3772 .. => .trusteeCA3772
  | .equivalentCA3773 .. => .equivalentCA3773
  | .statePriceCA3775 .. => .statePriceCA3775
  | .noSaleCA3776 .. => .noSaleCA3776
  | .priorAgencyCA3791 .. => .priorAgencyCA3791
  | .otherPublicCA3791_3 .. => .otherPublicCA3791_3

theorem recordedTaxSale_every_paragraph (x : RecordedTaxSaleQuestion) :
    coveredRows (recordedTaxSalePlan x) (recordedTaxSaleCode x).words ∧
    consequence ⟨recordedTaxSaleCode x,some true,.recordedTaxSale x⟩ = .effect (.recordedTaxSale (decidePlan (recordedTaxSalePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedTaxSaleFrom3792Code : RecordedTaxSaleFrom3792Question → Code
  | .jointCA3792 .. => .jointCA3792
  | .maxOptionCA3794 .. => .maxOptionCA3794
  | .controllerCA3795 .. => .controllerCA3795
  | .publishAgreementCA3798 .. => .publishAgreementCA3798
  | .costToAgencyCA3800 .. => .costToAgencyCA3800
  | .fixRequiredCA3804_2 .. => .fixRequiredCA3804_2
  | .trustFundCA3808 .. => .trustFundCA3808
  | .crossProceedCA3810 .. => .crossProceedCA3810
  | .saleMarginCA3813 .. => .saleMarginCA3813
  | .coagencyCA3841 .. => .coagencyCA3841
  | .knownClaimantCA3951 .. => .knownClaimantCA3951
  | .unknownCA3952 .. => .unknownCA3952
  | .unknownOrdinaryCA3953 .. => .unknownOrdinaryCA3953
  | .specialLienNameCA3954 .. => .specialLienNameCA3954
  | .necessaryPartiesCA3955 .. => .necessaryPartiesCA3955
  | .pendenceCA3956 .. => .pendenceCA3956
  | .summonsContentsCA3957 .. => .summonsContentsCA3957
  | .postingCA3958 .. => .postingCA3958
  | .knownServiceCA3959 .. => .knownServiceCA3959
  | .unknownServiceCA3960 .. => .unknownServiceCA3960
  | .rightsByPublicationCA3961 .. => .rightsByPublicationCA3961
  | .proceedsToTreasurerCA3965 .. => .proceedsToTreasurerCA3965
  | .bindingCA3968 .. => .bindingCA3968
  | .treasurerCA3971 .. => .treasurerCA3971
  | .specificCA3972 .. => .specificCA3972
  | .stillRedeemCA4101 .. => .stillRedeemCA4101
  | .additionalCA4101_5 .. => .additionalCA4101_5
  | .chargeCollectorCA4104_3 .. => .chargeCollectorCA4104_3
  | .receiptCA4106_1 .. => .receiptCA4106_1
  | .quietTitleCA4113 .. => .quietTitleCA4113
  | .removeCreditCA4142 .. => .removeCreditCA4142
  | .remainderRulesCA4159 .. => .remainderRulesCA4159
  | .backTaxCA4187 .. => .backTaxCA4187
  | .firstFifthCA4219 .. => .firstFifthCA4219
  | .usualCA4226 .. => .usualCA4226
  | .allPlansCA4336 .. => .allPlansCA4336

theorem recordedTaxSaleFrom3792_every_paragraph (x : RecordedTaxSaleFrom3792Question) :
    coveredRows (recordedTaxSaleFrom3792Plan x) (recordedTaxSaleFrom3792Code x).words ∧
    consequence ⟨recordedTaxSaleFrom3792Code x,some true,.recordedTaxSaleFrom3792 x⟩ = .effect (.recordedTaxSaleFrom3792 (decidePlan (recordedTaxSaleFrom3792Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .securedOathCA2857 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.securedOathCA2857 true true)
  | .footSecuredCA2858 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.footSecuredCA2858 [125] [125])
  | .delayedCA2860 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.delayedCA2860 3 15000)
  | .noCreditCA2861 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.noCreditCA2861 true 125 125)
  | .proofCA2862 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.proofCA2862 true false)
  | .dueCA2901 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.dueCA2901 true ⟨2025,4,16⟩)
  | .completeCA2902 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.completeCA2902 true true)
  | .mustCollectCA2903 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.mustCollectCA2903 true 15000)
  | .ratesCA2905 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.ratesCA2905 true 125 125 125 125)
  | .transmitCA2909_1 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.transmitCA2909_1 true true true)
  | .onRequestCA2910_7 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.onRequestCA2910_7 true true true 3)
  | .transferAuthorityCA2921_5 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.transferAuthorityCA2921_5 true true 125)
  | .dischargeCA2923 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.dischargeCA2923 true true true true)
  | .formCA2927_1 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.formCA2927_1 true true true)
  | .annualListCA2927_2 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.annualListCA2927_2 true [125] [125])
  | .certifyCA2927_3 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.certifyCA2927_3 true true)
  | .repairCA2927_4 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.repairCA2927_4 true true true)
  | .proofCA2927_5 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.proofCA2927_5 true true true false)
  | .partialReleaseCA2927_7 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.partialReleaseCA2927_7 true true 125 125 15000 125)
  | .conclusiveCA2928_1 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.conclusiveCA2928_1 true true true)
  | .priorRollRetentionCA2928 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.priorRollRetentionCA2928 true true true 2025)
  | .inventoryCA2952 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.inventoryCA2952 [125] [125])
  | .alternativeCA2953_1 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.alternativeCA2953_1 true true true true)
  | .priorityCA2956 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.priorityCA2956 true true)
  | .saleNoticeCA2957 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.saleNoticeCA2957 true 3 true 125)
  | .priorRedemptionCA2959 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.priorRedemptionCA2959 true true true)
  | .titleCA2960 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.titleCA2960 true true)
  | .excessCA2961 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.excessCA2961 125 15000 125 125 true)
  | .leftoverCA2962 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.leftoverCA2962 true true)
  | .outerDeadlineCA2963 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.outerDeadlineCA2963 ⟨2025,4,16⟩ 3)
  | .movedCA3002 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.movedCA3002 true true)
  | .civilCollectionCA3003 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.civilCollectionCA3003 true true true)
  | .suitEvidenceCA3004 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.suitEvidenceCA3004 true true false)
  | .serviceCostsCA3005 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.serviceCostsCA3005 125 15000 true)
  | .suitPeriodCA3007 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.suitPeriodCA3007 ⟨2025,4,16⟩ 3)
  | .amountCA3102 => interpretationOf library recordedPropertyCollectionFrom2857Code recordedPropertyCollectionFrom2857Plan
      .recordedPropertyCollectionFrom2857 .recordedPropertyCollectionFrom2857 recordedPropertyCollectionFrom2857_every_paragraph (.amountCA3102 true 15000 125 125)
  | .enforcementChargeCA3104_5 => interpretationOf library recordedPropertyCollectionFrom3104_5Code recordedPropertyCollectionFrom3104_5Plan
      .recordedPropertyCollectionFrom3104_5 .recordedPropertyCollectionFrom3104_5 recordedPropertyCollectionFrom3104_5_every_paragraph (.enforcementChargeCA3104_5 15000 125 125)
  | .renewCA3105 => interpretationOf library recordedPropertyCollectionFrom3104_5Code recordedPropertyCollectionFrom3104_5Plan
      .recordedPropertyCollectionFrom3104_5 .recordedPropertyCollectionFrom3104_5 recordedPropertyCollectionFrom3104_5_every_paragraph (.renewCA3105 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .executionCA3106 => interpretationOf library recordedPropertyCollectionFrom3104_5Code recordedPropertyCollectionFrom3104_5Plan
      .recordedPropertyCollectionFrom3104_5 .recordedPropertyCollectionFrom3104_5 recordedPropertyCollectionFrom3104_5_every_paragraph (.executionCA3106 true true true)
  | .postponedSaleCA3201 => interpretationOf library recordedPropertyCollectionFrom3104_5Code recordedPropertyCollectionFrom3104_5Plan
      .recordedPropertyCollectionFrom3104_5 .recordedPropertyCollectionFrom3104_5 recordedPropertyCollectionFrom3104_5_every_paragraph (.postponedSaleCA3201 true 125)
  | .warrantEquivalentCA3202 => interpretationOf library recordedPropertyCollectionFrom3104_5Code recordedPropertyCollectionFrom3104_5Plan
      .recordedPropertyCollectionFrom3104_5 .recordedPropertyCollectionFrom3104_5 recordedPropertyCollectionFrom3104_5_every_paragraph (.warrantEquivalentCA3202 true true)
  | .advanceCA3203 => interpretationOf library recordedPropertyCollectionFrom3104_5Code recordedPropertyCollectionFrom3104_5Plan
      .recordedPropertyCollectionFrom3104_5 .recordedPropertyCollectionFrom3104_5 recordedPropertyCollectionFrom3104_5_every_paragraph (.advanceCA3203 15000 125 true)
  | .feesToLienCA3204 => interpretationOf library recordedPropertyCollectionFrom3104_5Code recordedPropertyCollectionFrom3104_5Plan
      .recordedPropertyCollectionFrom3104_5 .recordedPropertyCollectionFrom3104_5 recordedPropertyCollectionFrom3104_5_every_paragraph (.feesToLienCA3204 125 125 125 125)
  | .postingsCA3353 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.postingsCA3353 true 125)
  | .publicationContractCA3383 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.publicationContractCA3383 true true)
  | .mayOrderCA3384 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.mayOrderCA3384 true)
  | .incorrectCA3438 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.incorrectCA3438 true)
  | .enterRollCA3439 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.enterRollCA3439 true ⟨2025,4,16⟩ 125)
  | .giveListCA3442 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.giveListCA3442 ⟨2025,4,16⟩)
  | .notifyAssessorCA3443 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.notifyAssessorCA3443 ⟨2025,4,16⟩)
  | .alternativeCA3443_5 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.alternativeCA3443_5 true)
  | .originalVoidCA3444 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.originalVoidCA3444 true 125 [2025])
  | .formPaymentCA3451 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.formPaymentCA3451 true true)
  | .dishonorCA3455 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.dishonorCA3455 true)
  | .descriptionByCA3691_3 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.descriptionByCA3691_3 2025)
  | .creditSaleCA3693_1 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.creditSaleCA3693_1 true true 125 3 true)
  | .necessaryCA3694 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.necessaryCA3694 true)
  | .removeParcelCA3698_8 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.removeParcelCA3698_8 true true)
  | .lateResolutionCA3699 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.lateResolutionCA3699 ⟨2025,4,16⟩ true)
  | .copyPublicationCA3700 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.copyPublicationCA3700 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ true)
  | .stateCopyCA3700_5 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.stateCopyCA3700_5 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true true)
  | .publicBidderCA3705 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.publicBidderCA3705 true true)
  | .deliveredCA3708_1 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.deliveredCA3708_1 true true)
  | .executeCA3708 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.executeCA3708 true)
  | .clericalCA3708_5 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.clericalCA3708_5 true true)
  | .conclusiveCA3711 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.conclusiveCA3711 true false)
  | .rankOfDeedsCA3713 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.rankOfDeedsCA3713 true true)
  | .trustCA3719 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.trustCA3719 125 125 125)
  | .claimBasisCA3721 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.claimBasisCA3721 true true true)
  | .stayShareCA3723 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.stayShareCA3723 true true 125)
  | .defendCA3726 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.defendCA3726 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩))
  | .quietBuyerCA3727 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.quietBuyerCA3727 true true)
  | .agreementTaxCA3771 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.agreementTaxCA3771 true true)
  | .trusteeCA3772 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.trusteeCA3772 true true)
  | .equivalentCA3773 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.equivalentCA3773 true true)
  | .statePriceCA3775 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.statePriceCA3775 true true true)
  | .noSaleCA3776 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.noSaleCA3776 true true 125 125)
  | .priorAgencyCA3791 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.priorAgencyCA3791 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ true true true)
  | .otherPublicCA3791_3 => interpretationOf library recordedTaxSaleCode recordedTaxSalePlan
      .recordedTaxSale .recordedTaxSale recordedTaxSale_every_paragraph (.otherPublicCA3791_3 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ true true)
  | .jointCA3792 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.jointCA3792 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ 125 true)
  | .maxOptionCA3794 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.maxOptionCA3794 ⟨2025,4,16⟩)
  | .controllerCA3795 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.controllerCA3795 true)
  | .publishAgreementCA3798 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.publishAgreementCA3798 true true true)
  | .costToAgencyCA3800 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.costToAgencyCA3800 true 15000)
  | .fixRequiredCA3804_2 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.fixRequiredCA3804_2 true)
  | .trustFundCA3808 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.trustFundCA3808 true 125)
  | .crossProceedCA3810 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.crossProceedCA3810 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .saleMarginCA3813 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.saleMarginCA3813 ⟨2025,4,16⟩)
  | .coagencyCA3841 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.coagencyCA3841 15000 true true)
  | .knownClaimantCA3951 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.knownClaimantCA3951 true true true true ⟨2025,4,16⟩)
  | .unknownCA3952 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.unknownCA3952 true true true)
  | .unknownOrdinaryCA3953 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.unknownOrdinaryCA3953 true true)
  | .specialLienNameCA3954 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.specialLienNameCA3954 true true)
  | .necessaryPartiesCA3955 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.necessaryPartiesCA3955 true true true true)
  | .pendenceCA3956 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.pendenceCA3956 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true)
  | .summonsContentsCA3957 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.summonsContentsCA3957 true true true true)
  | .postingCA3958 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.postingCA3958 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true)
  | .knownServiceCA3959 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.knownServiceCA3959 true true)
  | .unknownServiceCA3960 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.unknownServiceCA3960 true true)
  | .rightsByPublicationCA3961 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.rightsByPublicationCA3961 true ⟨2025,4,16⟩)
  | .proceedsToTreasurerCA3965 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.proceedsToTreasurerCA3965 true 125)
  | .bindingCA3968 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.bindingCA3968 true true true)
  | .treasurerCA3971 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.treasurerCA3971 true true)
  | .specificCA3972 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.specificCA3972 true true)
  | .stillRedeemCA4101 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.stillRedeemCA4101 true false)
  | .additionalCA4101_5 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.additionalCA4101_5 true)
  | .chargeCollectorCA4104_3 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.chargeCollectorCA4104_3 true 125)
  | .receiptCA4106_1 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.receiptCA4106_1 true true true)
  | .quietTitleCA4113 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.quietTitleCA4113 true true)
  | .removeCreditCA4142 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.removeCreditCA4142 125 125 125)
  | .remainderRulesCA4159 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.remainderRulesCA4159 true)
  | .backTaxCA4187 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.backTaxCA4187 125 125)
  | .firstFifthCA4219 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.firstFifthCA4219 125 125 true true true)
  | .usualCA4226 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.usualCA4226 true)
  | .allPlansCA4336 => interpretationOf library recordedTaxSaleFrom3792Code recordedTaxSaleFrom3792Plan
      .recordedTaxSaleFrom3792 .recordedTaxSaleFrom3792 recordedTaxSaleFrom3792_every_paragraph (.allPlansCA4336 125 125)

def catalog : List Code := [
  .securedOathCA2857, .footSecuredCA2858, .delayedCA2860, .noCreditCA2861, .proofCA2862,
  .dueCA2901, .completeCA2902, .mustCollectCA2903, .ratesCA2905, .transmitCA2909_1,
  .onRequestCA2910_7, .transferAuthorityCA2921_5, .dischargeCA2923, .formCA2927_1, .annualListCA2927_2,
  .certifyCA2927_3, .repairCA2927_4, .proofCA2927_5, .partialReleaseCA2927_7, .conclusiveCA2928_1,
  .priorRollRetentionCA2928, .inventoryCA2952, .alternativeCA2953_1, .priorityCA2956, .saleNoticeCA2957,
  .priorRedemptionCA2959, .titleCA2960, .excessCA2961, .leftoverCA2962, .outerDeadlineCA2963,
  .movedCA3002, .civilCollectionCA3003, .suitEvidenceCA3004, .serviceCostsCA3005, .suitPeriodCA3007,
  .amountCA3102, .enforcementChargeCA3104_5, .renewCA3105, .executionCA3106, .postponedSaleCA3201,
  .warrantEquivalentCA3202, .advanceCA3203, .feesToLienCA3204, .postingsCA3353, .publicationContractCA3383,
  .mayOrderCA3384, .incorrectCA3438, .enterRollCA3439, .giveListCA3442, .notifyAssessorCA3443,
  .alternativeCA3443_5, .originalVoidCA3444, .formPaymentCA3451, .dishonorCA3455, .descriptionByCA3691_3,
  .creditSaleCA3693_1, .necessaryCA3694, .removeParcelCA3698_8, .lateResolutionCA3699, .copyPublicationCA3700,
  .stateCopyCA3700_5, .publicBidderCA3705, .deliveredCA3708_1, .executeCA3708, .clericalCA3708_5,
  .conclusiveCA3711, .rankOfDeedsCA3713, .trustCA3719, .claimBasisCA3721, .stayShareCA3723,
  .defendCA3726, .quietBuyerCA3727, .agreementTaxCA3771, .trusteeCA3772, .equivalentCA3773,
  .statePriceCA3775, .noSaleCA3776, .priorAgencyCA3791, .otherPublicCA3791_3, .jointCA3792,
  .maxOptionCA3794, .controllerCA3795, .publishAgreementCA3798, .costToAgencyCA3800, .fixRequiredCA3804_2,
  .trustFundCA3808, .crossProceedCA3810, .saleMarginCA3813, .coagencyCA3841, .knownClaimantCA3951,
  .unknownCA3952, .unknownOrdinaryCA3953, .specialLienNameCA3954, .necessaryPartiesCA3955, .pendenceCA3956,
  .summonsContentsCA3957, .postingCA3958, .knownServiceCA3959, .unknownServiceCA3960, .rightsByPublicationCA3961,
  .proceedsToTreasurerCA3965, .bindingCA3968, .treasurerCA3971, .specificCA3972, .stillRedeemCA4101,
  .additionalCA4101_5, .chargeCollectorCA4104_3, .receiptCA4106_1, .quietTitleCA4113, .removeCreditCA4142,
  .remainderRulesCA4159, .backTaxCA4187, .firstFifthCA4219, .usualCA4226, .allPlansCA4336]
end TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Law

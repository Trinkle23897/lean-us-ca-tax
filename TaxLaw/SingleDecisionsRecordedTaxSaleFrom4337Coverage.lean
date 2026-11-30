import TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Rules
namespace TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedTaxSaleFrom4337Code : RecordedTaxSaleFrom4337Question → Code
  | .restartingCA4337 .. => .restartingCA4337
  | .abstractFormCA4372 .. => .abstractFormCA4372
  | .postEachCA4373 .. => .postEachCA4373
  | .certifyCA4374 .. => .certifyCA4374
  | .correctCA4375 .. => .correctCA4375
  | .evidenceCA4376 .. => .evidenceCA4376
  | .presumedSatisfiedCA4378 .. => .presumedSatisfiedCA4378
  | .afterOmissionCA4379 .. => .afterOmissionCA4379

theorem recordedTaxSaleFrom4337_every_paragraph (x : RecordedTaxSaleFrom4337Question) :
    coveredRows (recordedTaxSaleFrom4337Plan x) (recordedTaxSaleFrom4337Code x).words ∧
    consequence ⟨recordedTaxSaleFrom4337Code x,some true,.recordedTaxSaleFrom4337 x⟩ = .effect (.recordedTaxSaleFrom4337 (decidePlan (recordedTaxSaleFrom4337Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedProceedsCode : RecordedProceedsQuestion → Code
  | .penaltyAssignedCA4502 .. => .penaltyAssignedCA4502
  | .dateAttachedCA4503 .. => .dateAttachedCA4503
  | .remainsCA4504 .. => .remainsCA4504
  | .earmarkCA4512 .. => .earmarkCA4512
  | .owedLimitCA4513 .. => .owedLimitCA4513
  | .eligibleCA4521 .. => .eligibleCA4521
  | .collectionsEntryCA4522 .. => .collectionsEntryCA4522
  | .endCollectionCA4525 .. => .endCollectionCA4525
  | .listCertificateCA4529 .. => .listCertificateCA4529
  | .transferCA4530 .. => .transferCA4530
  | .statePortionCA4651_2 .. => .statePortionCA4651_2
  | .accountsCA4651_4 .. => .accountsCA4651_4
  | .currentCA4653 .. => .currentCA4653
  | .federalLieuCA4653_2 .. => .federalLieuCA4653_2
  | .delinquentListCostCA4653_8 .. => .delinquentListCostCA4653_8
  | .currentMovableCA4655 .. => .currentMovableCA4655
  | .movablePenaltyCA4655_4 .. => .movablePenaltyCA4655_4
  | .priorAssessmentCA4656_1 .. => .priorAssessmentCA4656_1
  | .priorTaxCA4656 .. => .priorTaxCA4656
  | .holdPlanCA4656_6 .. => .holdPlanCA4656_6
  | .distributionOnTerminationCA4656_7 .. => .distributionOnTerminationCA4656_7
  | .delinquentMovableCA4658 .. => .delinquentMovableCA4658
  | .lateMovablePenaltyCA4658_4 .. => .lateMovablePenaltyCA4658_4
  | .trustTaxCA4671 .. => .trustTaxCA4671
  | .trustAssessmentCA4671_3 .. => .trustAssessmentCA4671_3
  | .notifyCostCA4672_2 .. => .notifyCostCA4672_2
  | .releasedCA4674 .. => .releasedCA4674
  | .stopAgencyCA4702_7 .. => .stopAgencyCA4702_7
  | .orangeReserveCA4703_3 .. => .orangeReserveCA4703_3
  | .stillExtendCA4704 .. => .stillExtendCA4704
  | .firstSecondCA4706 .. => .firstSecondCA4706
  | .advanceAssessmentCA4713_5 .. => .advanceAssessmentCA4713_5
  | .limitsOnWithdrawalCA4714 .. => .limitsOnWithdrawalCA4714
  | .depositoryCA4715 .. => .depositoryCA4715
  | .floorMandatoryCA4716 .. => .floorMandatoryCA4716
  | .retroactivityCA5096_5 .. => .retroactivityCA5096_5

theorem recordedProceeds_every_paragraph (x : RecordedProceedsQuestion) :
    coveredRows (recordedProceedsPlan x) (recordedProceedsCode x).words ∧
    consequence ⟨recordedProceedsCode x,some true,.recordedProceeds x⟩ = .effect (.recordedProceeds (decidePlan (recordedProceedsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedProceedsFrom5097_03Code : RecordedProceedsFrom5097_03Question → Code
  | .notImpoundedCA5097_03 .. => .notImpoundedCA5097_03
  | .veteranCorrectionCA5097_3 .. => .veteranCorrectionCA5097_3
  | .mayIncludeCA5099 .. => .mayIncludeCA5099
  | .stateMoneyCA5100 .. => .stateMoneyCA5100
  | .fundSourceCA5101 .. => .fundSourceCA5101
  | .moveToCountyCA5102 .. => .moveToCountyCA5102
  | .creditInsteadCA5103 .. => .creditInsteadCA5103
  | .chargesBaseCA5106 .. => .chargesBaseCA5106
  | .includeChargesCA5107 .. => .includeChargesCA5107
  | .automaticVeteransCA5108 .. => .automaticVeteransCA5108
  | .partOnlyCA5143 .. => .partOnlyCA5143
  | .judgmentCA5144 .. => .judgmentCA5144
  | .precedenceCA5149 .. => .precedenceCA5149
  | .lateBaseCA5149_5 .. => .lateBaseCA5149_5
  | .courtInterestCA5150_5 .. => .courtInterestCA5150_5
  | .ancillaryFeesCA5152 .. => .ancillaryFeesCA5152
  | .impoundedInterestCA5153 .. => .impoundedInterestCA5153
  | .evidenceCA5170 .. => .evidenceCA5170

theorem recordedProceedsFrom5097_03_every_paragraph (x : RecordedProceedsFrom5097_03Question) :
    coveredRows (recordedProceedsFrom5097_03Plan x) (recordedProceedsFrom5097_03Code x).words ∧
    consequence ⟨recordedProceedsFrom5097_03Code x,some true,.recordedProceedsFrom5097_03 x⟩ = .effect (.recordedProceedsFrom5097_03 (decidePlan (recordedProceedsFrom5097_03Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedTransportCode : RecordedTransportQuestion → Code
  | .registrationPeriodCA10705 .. => .registrationPeriodCA10705
  | .distributionCA10706 .. => .distributionCA10706
  | .subjectCA10751 .. => .subjectCA10751
  | .nevadaCA10752_7 .. => .nevadaCA10752_7
  | .specialCA10753_5 .. => .specialCA10753_5
  | .irpCA10754_1 .. => .irpCA10754_1
  | .prorationCA10755 .. => .prorationCA10755
  | .restartCA10756 .. => .restartCA10756
  | .appliesCA10767 .. => .appliesCA10767
  | .exceptedCA10768 .. => .exceptedCA10768
  | .lateCA10769 .. => .lateCA10769
  | .tribalCA10781_1 .. => .tribalCA10781_1
  | .ownershipCA10781 .. => .ownershipCA10781
  | .campusCA10786 .. => .campusCA10786
  | .airPatrolCA10787 .. => .airPatrolCA10787
  | .receiptCA10852 .. => .receiptCA10852
  | .delinquentCA10853 .. => .delinquentCA10853
  | .dishonorCA10854_1 .. => .dishonorCA10854_1
  | .codePenaltyCA10854 .. => .codePenaltyCA10854
  | .repossessedCA10857 .. => .repossessedCA10857
  | .lienCA10876 .. => .lienCA10876
  | .remedyCA10877 .. => .remedyCA10877
  | .errorCA10901 .. => .errorCA10901
  | .agencyCA10951 .. => .agencyCA10951
  | .staffCA10952 .. => .staffCA10952
  | .coachGeneralCA11003_1 .. => .coachGeneralCA11003_1
  | .cityExclusionCA11005_2 .. => .cityExclusionCA11005_2
  | .electionCA11005_5 .. => .electionCA11005_5
  | .personCA11204 .. => .personCA11204
  | .classCA11206 .. => .classCA11206
  | .inLieuCA11252 .. => .inLieuCA11252
  | .reportTimeCA11272 .. => .reportTimeCA11272
  | .valueCA11291 .. => .valueCA11291
  | .estimateCA11311 .. => .estimateCA11311
  | .serviceCA11312 .. => .serviceCA11312
  | .redetermineCA11314 .. => .redetermineCA11314

theorem recordedTransport_every_paragraph (x : RecordedTransportQuestion) :
    coveredRows (recordedTransportPlan x) (recordedTransportCode x).words ∧
    consequence ⟨recordedTransportCode x,some true,.recordedTransport x⟩ = .effect (.recordedTransport (decidePlan (recordedTransportPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .restartingCA4337 => interpretationOf library recordedTaxSaleFrom4337Code recordedTaxSaleFrom4337Plan
      .recordedTaxSaleFrom4337 .recordedTaxSaleFrom4337 recordedTaxSaleFrom4337_every_paragraph (.restartingCA4337 true true 15000)
  | .abstractFormCA4372 => interpretationOf library recordedTaxSaleFrom4337Code recordedTaxSaleFrom4337Plan
      .recordedTaxSaleFrom4337 .recordedTaxSaleFrom4337 recordedTaxSaleFrom4337_every_paragraph (.abstractFormCA4372 true true)
  | .postEachCA4373 => interpretationOf library recordedTaxSaleFrom4337Code recordedTaxSaleFrom4337Plan
      .recordedTaxSaleFrom4337 .recordedTaxSaleFrom4337 recordedTaxSaleFrom4337_every_paragraph (.postEachCA4373 125 2025 2025)
  | .certifyCA4374 => interpretationOf library recordedTaxSaleFrom4337Code recordedTaxSaleFrom4337Plan
      .recordedTaxSaleFrom4337 .recordedTaxSaleFrom4337 recordedTaxSaleFrom4337_every_paragraph (.certifyCA4374 true)
  | .correctCA4375 => interpretationOf library recordedTaxSaleFrom4337Code recordedTaxSaleFrom4337Plan
      .recordedTaxSaleFrom4337 .recordedTaxSaleFrom4337 recordedTaxSaleFrom4337_every_paragraph (.correctCA4375 true true)
  | .evidenceCA4376 => interpretationOf library recordedTaxSaleFrom4337Code recordedTaxSaleFrom4337Plan
      .recordedTaxSaleFrom4337 .recordedTaxSaleFrom4337 recordedTaxSaleFrom4337_every_paragraph (.evidenceCA4376 true true)
  | .presumedSatisfiedCA4378 => interpretationOf library recordedTaxSaleFrom4337Code recordedTaxSaleFrom4337Plan
      .recordedTaxSaleFrom4337 .recordedTaxSaleFrom4337 recordedTaxSaleFrom4337_every_paragraph (.presumedSatisfiedCA4378 true true true true)
  | .afterOmissionCA4379 => interpretationOf library recordedTaxSaleFrom4337Code recordedTaxSaleFrom4337Plan
      .recordedTaxSaleFrom4337 .recordedTaxSaleFrom4337 recordedTaxSaleFrom4337_every_paragraph (.afterOmissionCA4379 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) ⟨2025,4,16⟩)
  | .penaltyAssignedCA4502 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.penaltyAssignedCA4502 true "Oak County")
  | .dateAttachedCA4503 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.dateAttachedCA4503 "Oak County" ⟨2025,4,16⟩)
  | .remainsCA4504 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.remainsCA4504 true true)
  | .earmarkCA4512 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.earmarkCA4512 true true)
  | .owedLimitCA4513 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.owedLimitCA4513 125 125)
  | .eligibleCA4521 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.eligibleCA4521 true true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .collectionsEntryCA4522 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.collectionsEntryCA4522 125 125)
  | .endCollectionCA4525 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.endCollectionCA4525 true 125)
  | .listCertificateCA4529 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.listCertificateCA4529 true true true true true)
  | .transferCA4530 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.transferCA4530 true true true true)
  | .statePortionCA4651_2 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.statePortionCA4651_2 125 true)
  | .accountsCA4651_4 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.accountsCA4651_4 true true)
  | .currentCA4653 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.currentCA4653 true true)
  | .federalLieuCA4653_2 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.federalLieuCA4653_2 true true true)
  | .delinquentListCostCA4653_8 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.delinquentListCostCA4653_8 125)
  | .currentMovableCA4655 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.currentMovableCA4655 true true)
  | .movablePenaltyCA4655_4 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.movablePenaltyCA4655_4 125 125)
  | .priorAssessmentCA4656_1 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.priorAssessmentCA4656_1 true false)
  | .priorTaxCA4656 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.priorTaxCA4656 true true)
  | .holdPlanCA4656_6 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.holdPlanCA4656_6 125 125)
  | .distributionOnTerminationCA4656_7 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.distributionOnTerminationCA4656_7 true 125 125)
  | .delinquentMovableCA4658 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.delinquentMovableCA4658 true true)
  | .lateMovablePenaltyCA4658_4 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.lateMovablePenaltyCA4658_4 125 125)
  | .trustTaxCA4671 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.trustTaxCA4671 true true)
  | .trustAssessmentCA4671_3 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.trustAssessmentCA4671_3 true true)
  | .notifyCostCA4672_2 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.notifyCostCA4672_2 3 125)
  | .releasedCA4674 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.releasedCA4674 true 125 125)
  | .stopAgencyCA4702_7 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.stopAgencyCA4702_7 true true true 125 15000)
  | .orangeReserveCA4703_3 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.orangeReserveCA4703_3 true true true true)
  | .stillExtendCA4704 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.stillExtendCA4704 true true)
  | .firstSecondCA4706 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.firstSecondCA4706 125 125 125 15000)
  | .advanceAssessmentCA4713_5 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.advanceAssessmentCA4713_5 true true 125)
  | .limitsOnWithdrawalCA4714 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.limitsOnWithdrawalCA4714 true true 125)
  | .depositoryCA4715 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.depositoryCA4715 true true)
  | .floorMandatoryCA4716 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.floorMandatoryCA4716 125 125)
  | .retroactivityCA5096_5 => interpretationOf library recordedProceedsCode recordedProceedsPlan
      .recordedProceeds .recordedProceeds recordedProceeds_every_paragraph (.retroactivityCA5096_5 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .notImpoundedCA5097_03 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.notImpoundedCA5097_03 15000 125)
  | .veteranCorrectionCA5097_3 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.veteranCorrectionCA5097_3 true 125 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .mayIncludeCA5099 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.mayIncludeCA5099 3 3)
  | .stateMoneyCA5100 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.stateMoneyCA5100 125)
  | .fundSourceCA5101 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.fundSourceCA5101 true true)
  | .moveToCountyCA5102 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.moveToCountyCA5102 true true true)
  | .creditInsteadCA5103 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.creditInsteadCA5103 true 15000 125 125 125)
  | .chargesBaseCA5106 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.chargesBaseCA5106 true 15000)
  | .includeChargesCA5107 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.includeChargesCA5107 15000 125 125 15000)
  | .automaticVeteransCA5108 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.automaticVeteransCA5108 true true)
  | .partOnlyCA5143 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.partOnlyCA5143 [125] [125])
  | .judgmentCA5144 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.judgmentCA5144 true 15000)
  | .precedenceCA5149 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.precedenceCA5149 true false)
  | .lateBaseCA5149_5 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.lateBaseCA5149_5 true 15000)
  | .courtInterestCA5150_5 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.courtInterestCA5150_5 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .ancillaryFeesCA5152 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.ancillaryFeesCA5152 true true true 125)
  | .impoundedInterestCA5153 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.impoundedInterestCA5153 true [125])
  | .evidenceCA5170 => interpretationOf library recordedProceedsFrom5097_03Code recordedProceedsFrom5097_03Plan
      .recordedProceedsFrom5097_03 .recordedProceedsFrom5097_03 recordedProceedsFrom5097_03_every_paragraph (.evidenceCA5170 true true)
  | .registrationPeriodCA10705 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.registrationPeriodCA10705 ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .distributionCA10706 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.distributionCA10706 true true)
  | .subjectCA10751 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.subjectCA10751 true true true true)
  | .nevadaCA10752_7 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.nevadaCA10752_7 true true)
  | .specialCA10753_5 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.specialCA10753_5 true)
  | .irpCA10754_1 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.irpCA10754_1 true ⟨2025,4,16⟩ 125)
  | .prorationCA10755 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.prorationCA10755 125 3)
  | .restartCA10756 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.restartCA10756 true true)
  | .appliesCA10767 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.appliesCA10767 true false)
  | .exceptedCA10768 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.exceptedCA10768 true 125)
  | .lateCA10769 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.lateCA10769 true true false)
  | .tribalCA10781_1 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.tribalCA10781_1 true true true)
  | .ownershipCA10781 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.ownershipCA10781 true true true true true)
  | .campusCA10786 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.campusCA10786 true 125 125 true true)
  | .airPatrolCA10787 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.airPatrolCA10787 true true true true)
  | .receiptCA10852 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.receiptCA10852 true false)
  | .delinquentCA10853 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.delinquentCA10853 true true false)
  | .dishonorCA10854_1 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.dishonorCA10854_1 true 125 125)
  | .codePenaltyCA10854 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.codePenaltyCA10854 true true 125)
  | .repossessedCA10857 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.repossessedCA10857 ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩ true)
  | .lienCA10876 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.lienCA10876 true true true 125 125)
  | .remedyCA10877 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.remedyCA10877 true true)
  | .errorCA10901 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.errorCA10901 125 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) true)
  | .agencyCA10951 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.agencyCA10951 true)
  | .staffCA10952 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.staffCA10952 true)
  | .coachGeneralCA11003_1 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.coachGeneralCA11003_1 true 125)
  | .cityExclusionCA11005_2 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.cityExclusionCA11005_2 true true true)
  | .electionCA11005_5 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.electionCA11005_5 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩))
  | .personCA11204 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.personCA11204 true true)
  | .classCA11206 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.classCA11206 "Oak County")
  | .inLieuCA11252 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.inLieuCA11252 true true true)
  | .reportTimeCA11272 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.reportTimeCA11272 2025 true true 3)
  | .valueCA11291 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.valueCA11291 15000 125)
  | .estimateCA11311 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.estimateCA11311 true 2025 125)
  | .serviceCA11312 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.serviceCA11312 true true true)
  | .redetermineCA11314 => interpretationOf library recordedTransportCode recordedTransportPlan
      .recordedTransport .recordedTransport recordedTransport_every_paragraph (.redetermineCA11314 true true)

def catalog : List Code := [
  .restartingCA4337, .abstractFormCA4372, .postEachCA4373, .certifyCA4374, .correctCA4375,
  .evidenceCA4376, .presumedSatisfiedCA4378, .afterOmissionCA4379, .penaltyAssignedCA4502, .dateAttachedCA4503,
  .remainsCA4504, .earmarkCA4512, .owedLimitCA4513, .eligibleCA4521, .collectionsEntryCA4522,
  .endCollectionCA4525, .listCertificateCA4529, .transferCA4530, .statePortionCA4651_2, .accountsCA4651_4,
  .currentCA4653, .federalLieuCA4653_2, .delinquentListCostCA4653_8, .currentMovableCA4655, .movablePenaltyCA4655_4,
  .priorAssessmentCA4656_1, .priorTaxCA4656, .holdPlanCA4656_6, .distributionOnTerminationCA4656_7, .delinquentMovableCA4658,
  .lateMovablePenaltyCA4658_4, .trustTaxCA4671, .trustAssessmentCA4671_3, .notifyCostCA4672_2, .releasedCA4674,
  .stopAgencyCA4702_7, .orangeReserveCA4703_3, .stillExtendCA4704, .firstSecondCA4706, .advanceAssessmentCA4713_5,
  .limitsOnWithdrawalCA4714, .depositoryCA4715, .floorMandatoryCA4716, .retroactivityCA5096_5, .notImpoundedCA5097_03,
  .veteranCorrectionCA5097_3, .mayIncludeCA5099, .stateMoneyCA5100, .fundSourceCA5101, .moveToCountyCA5102,
  .creditInsteadCA5103, .chargesBaseCA5106, .includeChargesCA5107, .automaticVeteransCA5108, .partOnlyCA5143,
  .judgmentCA5144, .precedenceCA5149, .lateBaseCA5149_5, .courtInterestCA5150_5, .ancillaryFeesCA5152,
  .impoundedInterestCA5153, .evidenceCA5170, .registrationPeriodCA10705, .distributionCA10706, .subjectCA10751,
  .nevadaCA10752_7, .specialCA10753_5, .irpCA10754_1, .prorationCA10755, .restartCA10756,
  .appliesCA10767, .exceptedCA10768, .lateCA10769, .tribalCA10781_1, .ownershipCA10781,
  .campusCA10786, .airPatrolCA10787, .receiptCA10852, .delinquentCA10853, .dishonorCA10854_1,
  .codePenaltyCA10854, .repossessedCA10857, .lienCA10876, .remedyCA10877, .errorCA10901,
  .agencyCA10951, .staffCA10952, .coachGeneralCA11003_1, .cityExclusionCA11005_2, .electionCA11005_5,
  .personCA11204, .classCA11206, .inLieuCA11252, .reportTimeCA11272, .valueCA11291,
  .estimateCA11311, .serviceCA11312, .redetermineCA11314]
end TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Law

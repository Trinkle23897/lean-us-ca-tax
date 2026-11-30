import TaxLaw.SingleDecisionsRecordedEqualizationRules
namespace TaxLaw.SingleDecisionsRecordedEqualizationLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedEqualizationCode : RecordedEqualizationQuestion → Code
  | .inspectionCA1602 .. => .inspectionCA1602
  | .privateSegmentCA1605_4 .. => .privateSegmentCA1605_4
  | .notifyApplicantCA1605_6 .. => .notifyApplicantCA1605_6
  | .beforeReductionCA1607 .. => .beforeReductionCA1607
  | .examWaiverCA1608 .. => .examWaiverCA1608
  | .evidenceCA1609 .. => .evidenceCA1609
  | .protectedMaterialCA1609_6 .. => .protectedMaterialCA1609_6
  | .presenceCA1610_2 .. => .presenceCA1610_2
  | .knownFalseCA1610_4 .. => .knownFalseCA1610_4
  | .noUniformChangeCA1610_6 .. => .noUniformChangeCA1610_6
  | .recordingCA1611 .. => .recordingCA1611
  | .feeWithoutLimit800CA1611_6 .. => .feeWithoutLimit800CA1611_6
  | .paidConflictCA1612_5 .. => .paidConflictCA1612_5
  | .governmentReviewCA1615 .. => .governmentReviewCA1615
  | .countyCreatesCA1620 .. => .countyCreatesCA1620
  | .boardsCA1621 .. => .boardsCA1621
  | .originalDrawCA1622 .. => .originalDrawCA1622
  | .appointCA1623_1 .. => .appointCA1623_1
  | .recuseCA1624_2 .. => .recuseCA1624_2
  | .removalCA1625 .. => .removalCA1625
  | .increaseBoardsCA1626_1 .. => .increaseBoardsCA1626_1
  | .endBoardsCA1626 .. => .endBoardsCA1626
  | .clerkCA1628 .. => .clerkCA1628
  | .localOfficerCA1636 .. => .localOfficerCA1636
  | .legalCounselCA1638 .. => .legalCounselCA1638
  | .recommendCA1639 .. => .recommendCA1639
  | .informBindingCA1640 .. => .informBindingCA1640
  | .extendedCA1641_2 .. => .extendedCA1641_2
  | .transmitPanelCA1644 .. => .transmitPanelCA1644
  | .oneUnitCA1645_5 .. => .oneUnitCA1645_5
  | .applyChangesCA1646_1 .. => .applyChangesCA1646_1
  | .verifiedCA1647 .. => .verifiedCA1647
  | .showBoardCA1648 .. => .showBoardCA1648
  | .sendCA1649 .. => .sendCA1649
  | .auditorPenaltyCA1650 .. => .auditorPenaltyCA1650
  | .unsecuredRollCA1651 .. => .unsecuredRollCA1651

theorem recordedEqualization_every_paragraph (x : RecordedEqualizationQuestion) :
    coveredRows (recordedEqualizationPlan x) (recordedEqualizationCode x).words ∧
    consequence ⟨recordedEqualizationCode x,some true,.recordedEqualization x⟩ = .effect (.recordedEqualization (decidePlan (recordedEqualizationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedEqualizationFrom1717Code : RecordedEqualizationFrom1717Question → Code
  | .technicalCA1717 .. => .technicalCA1717
  | .authorityCA1718 .. => .authorityCA1718
  | .countyChargeCA1719 .. => .countyChargeCA1719
  | .noDelegationCA1720 .. => .noDelegationCA1720
  | .soleRoutesCA1721 .. => .soleRoutesCA1721
  | .uniformRulesCA1752_2 .. => .uniformRulesCA1752_2
  | .defaultArticlesCA1752_3 .. => .defaultArticlesCA1752_3
  | .supervisorExclusionCA1753_2 .. => .supervisorExclusionCA1753_2
  | .superiorWhereCA1753_3 .. => .superiorWhereCA1753_3
  | .accessionCA1755 .. => .accessionCA1755
  | .mirrorMethodsCA1816 .. => .mirrorMethodsCA1816
  | .correctNowCA1841 .. => .correctNowCA1841
  | .fullRollCA2051 .. => .fullRollCA2051
  | .publicPropertyCA2056 .. => .publicPropertyCA2056
  | .excludeWaterRightsCA2125 .. => .excludeWaterRightsCA2125

theorem recordedEqualizationFrom1717_every_paragraph (x : RecordedEqualizationFrom1717Question) :
    coveredRows (recordedEqualizationFrom1717Plan x) (recordedEqualizationFrom1717Code x).words ∧
    consequence ⟨recordedEqualizationFrom1717Code x,some true,.recordedEqualizationFrom1717 x⟩ = .effect (.recordedEqualizationFrom1717 (decidePlan (recordedEqualizationFrom1717Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedLevyCode : RecordedLevyQuestion → Code
  | .rollOrderCA2152_5 .. => .rollOrderCA2152_5
  | .parcelSecurityCA2187 .. => .parcelSecurityCA2187
  | .otherOwnerCA2188_1 .. => .otherOwnerCA2188_1
  | .sameLandCA2188 .. => .sameLandCA2188
  | .condoCA2188_3 .. => .condoCA2188_3
  | .stateBilledCA2189_1 .. => .stateBilledCA2189_1
  | .clearanceCA2189_8 .. => .clearanceCA2189_8
  | .veteransBoardCA2190_1 .. => .veteransBoardCA2190_1
  | .interestItselfCA2190_2 .. => .interestItselfCA2190_2
  | .noRecordCA2191_10 .. => .noRecordCA2191_10
  | .statePriorityCA2192_1 .. => .statePriorityCA2192_1
  | .officerProceedsCA2192_2 .. => .officerProceedsCA2192_2
  | .definitionsCA2201 .. => .definitionsCA2201
  | .adValoremCA2202 .. => .adValoremCA2202
  | .classifiedCA2204 .. => .classifiedCA2204
  | .judicialCA2205 .. => .judicialCA2205
  | .federalCostsCA2206 .. => .federalCostsCA2206
  | .ballotCostsCA2206_5 .. => .ballotCostsCA2206_5
  | .legislatedCA2210 .. => .legislatedCA2210
  | .livingCA2212 .. => .livingCA2212
  | .rateDefinitionCA2213 .. => .rateDefinitionCA2213
  | .salesDefinitionCA2214 .. => .salesDefinitionCA2214
  | .specialCA2215 .. => .specialCA2215
  | .deemedSpecialCA2216 .. => .deemedSpecialCA2216
  | .reviewBudgetCA2230_5 .. => .reviewBudgetCA2230_5
  | .reduceNextCA2237_4 .. => .reduceNextCA2237_4
  | .articleAppliesCA2240 .. => .articleAppliesCA2240
  | .financeHearingCA2242 .. => .financeHearingCA2242
  | .estimatedYearsCA2243 .. => .estimatedYearsCA2243
  | .floorCA2244 .. => .floorCA2244
  | .detentionCA2246_2 .. => .detentionCA2246_2
  | .outsideLimitCA2260 .. => .outsideLimitCA2260
  | .adjust135CA2260_5 .. => .adjust135CA2260_5
  | .countyBaseCA2261 .. => .countyBaseCA2261
  | .auditTransferCA2261_2 .. => .auditTransferCA2261_2
  | .successorCA2262_2 .. => .successorCA2262_2

theorem recordedLevy_every_paragraph (x : RecordedLevyQuestion) :
    coveredRows (recordedLevyPlan x) (recordedLevyCode x).words ∧
    consequence ⟨recordedLevyCode x,some true,.recordedLevy x⟩ = .effect (.recordedLevy (decidePlan (recordedLevyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .inspectionCA1602 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.inspectionCA1602 true true)
  | .privateSegmentCA1605_4 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.privateSegmentCA1605_4 true true true true)
  | .notifyApplicantCA1605_6 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.notifyApplicantCA1605_6 true true true 3)
  | .beforeReductionCA1607 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.beforeReductionCA1607 true true true)
  | .examWaiverCA1608 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.examWaiverCA1608 true true true true)
  | .evidenceCA1609 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.evidenceCA1609 true true true)
  | .protectedMaterialCA1609_6 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.protectedMaterialCA1609_6 true true)
  | .presenceCA1610_2 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.presenceCA1610_2 true true)
  | .knownFalseCA1610_4 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.knownFalseCA1610_4 true true true true)
  | .noUniformChangeCA1610_6 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.noUniformChangeCA1610_6 true true)
  | .recordingCA1611 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.recordingCA1611 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .feeWithoutLimit800CA1611_6 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.feeWithoutLimit800CA1611_6 true true true 125)
  | .paidConflictCA1612_5 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.paidConflictCA1612_5 true true true)
  | .governmentReviewCA1615 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.governmentReviewCA1615 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .countyCreatesCA1620 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.countyCreatesCA1620 true true true)
  | .boardsCA1621 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.boardsCA1621 true true)
  | .originalDrawCA1622 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.originalDrawCA1622 true [125] 3 125)
  | .appointCA1623_1 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.appointCA1623_1 true true true)
  | .recuseCA1624_2 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.recuseCA1624_2 true true true)
  | .removalCA1625 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.removalCA1625 true true)
  | .increaseBoardsCA1626_1 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.increaseBoardsCA1626_1 true true true 3)
  | .endBoardsCA1626 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.endBoardsCA1626 true true)
  | .clerkCA1628 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.clerkCA1628 true true true)
  | .localOfficerCA1636 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.localOfficerCA1636 true true true)
  | .legalCounselCA1638 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.legalCounselCA1638 true true)
  | .recommendCA1639 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.recommendCA1639 true true false)
  | .informBindingCA1640 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.informBindingCA1640 true true true)
  | .extendedCA1641_2 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.extendedCA1641_2 true true true (some 125))
  | .transmitPanelCA1644 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.transmitPanelCA1644 true 3)
  | .oneUnitCA1645_5 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.oneUnitCA1645_5 true true true)
  | .applyChangesCA1646_1 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.applyChangesCA1646_1 true true)
  | .verifiedCA1647 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.verifiedCA1647 true true true 2025)
  | .showBoardCA1648 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.showBoardCA1648 [125] [125])
  | .sendCA1649 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.sendCA1649 true true true)
  | .auditorPenaltyCA1650 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.auditorPenaltyCA1650 true)
  | .unsecuredRollCA1651 => interpretationOf library recordedEqualizationCode recordedEqualizationPlan
      .recordedEqualization .recordedEqualization recordedEqualization_every_paragraph (.unsecuredRollCA1651 true true)
  | .technicalCA1717 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.technicalCA1717 true)
  | .authorityCA1718 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.authorityCA1718 true)
  | .countyChargeCA1719 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.countyChargeCA1719 15000)
  | .noDelegationCA1720 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.noDelegationCA1720 true true)
  | .soleRoutesCA1721 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.soleRoutesCA1721 true true true)
  | .uniformRulesCA1752_2 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.uniformRulesCA1752_2 true true)
  | .defaultArticlesCA1752_3 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.defaultArticlesCA1752_3 125 true true)
  | .supervisorExclusionCA1753_2 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.supervisorExclusionCA1753_2 true true)
  | .superiorWhereCA1753_3 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.superiorWhereCA1753_3 true 3)
  | .accessionCA1755 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.accessionCA1755 125 125 true)
  | .mirrorMethodsCA1816 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.mirrorMethodsCA1816 true true)
  | .correctNowCA1841 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.correctNowCA1841 true true 125)
  | .fullRollCA2051 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.fullRollCA2051 [125] [125])
  | .publicPropertyCA2056 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.publicPropertyCA2056 true true true true 125)
  | .excludeWaterRightsCA2125 => interpretationOf library recordedEqualizationFrom1717Code recordedEqualizationFrom1717Plan
      .recordedEqualizationFrom1717 .recordedEqualizationFrom1717 recordedEqualizationFrom1717_every_paragraph (.excludeWaterRightsCA2125 true true 15000 125)
  | .rollOrderCA2152_5 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.rollOrderCA2152_5 true true 125)
  | .parcelSecurityCA2187 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.parcelSecurityCA2187 125 125 125 125)
  | .otherOwnerCA2188_1 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.otherOwnerCA2188_1 true true true)
  | .sameLandCA2188 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.sameLandCA2188 true true)
  | .condoCA2188_3 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.condoCA2188_3 true true true)
  | .stateBilledCA2189_1 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.stateBilledCA2189_1 true true)
  | .clearanceCA2189_8 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.clearanceCA2189_8 true true true true)
  | .veteransBoardCA2190_1 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.veteransBoardCA2190_1 true 15000 125 15000)
  | .interestItselfCA2190_2 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.interestItselfCA2190_2 true true true true)
  | .noRecordCA2191_10 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.noRecordCA2191_10 15000 125)
  | .statePriorityCA2192_1 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.statePriorityCA2192_1 true true)
  | .officerProceedsCA2192_2 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.officerProceedsCA2192_2 true true true 125 125 125)
  | .definitionsCA2201 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.definitionsCA2201 true)
  | .adValoremCA2202 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.adValoremCA2202 true true)
  | .classifiedCA2204 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.classifiedCA2204 true true)
  | .judicialCA2205 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.judicialCA2205 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true true true true)
  | .federalCostsCA2206 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.federalCostsCA2206 ⟨2025,4,16⟩ true true true true)
  | .ballotCostsCA2206_5 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.ballotCostsCA2206_5 ⟨2025,4,16⟩ true true true)
  | .legislatedCA2210 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.legislatedCA2210 true ⟨2025,4,16⟩)
  | .livingCA2212 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.livingCA2212 125 125)
  | .rateDefinitionCA2213 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.rateDefinitionCA2213 true true true)
  | .salesDefinitionCA2214 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.salesDefinitionCA2214 true true 125)
  | .specialCA2215 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.specialCA2215 true true true true true)
  | .deemedSpecialCA2216 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.deemedSpecialCA2216 true true true)
  | .reviewBudgetCA2230_5 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.reviewBudgetCA2230_5 2025 125 125)
  | .reduceNextCA2237_4 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.reduceNextCA2237_4 true 125)
  | .articleAppliesCA2240 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.articleAppliesCA2240 125)
  | .financeHearingCA2242 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.financeHearingCA2242 true)
  | .estimatedYearsCA2243 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.estimatedYearsCA2243 ⟨2025,4,16⟩)
  | .floorCA2244 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.floorCA2244 true true)
  | .detentionCA2246_2 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.detentionCA2246_2 true true 15000 125 125)
  | .outsideLimitCA2260 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.outsideLimitCA2260 true true true true true true true)
  | .adjust135CA2260_5 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.adjust135CA2260_5 true true)
  | .countyBaseCA2261 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.countyBaseCA2261 true [125] [125])
  | .auditTransferCA2261_2 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.auditTransferCA2261_2 true 2025 125 125 125)
  | .successorCA2262_2 => interpretationOf library recordedLevyCode recordedLevyPlan
      .recordedLevy .recordedLevy recordedLevy_every_paragraph (.successorCA2262_2 true true true 125)

def catalog : List Code := [
  .inspectionCA1602, .privateSegmentCA1605_4, .notifyApplicantCA1605_6, .beforeReductionCA1607, .examWaiverCA1608,
  .evidenceCA1609, .protectedMaterialCA1609_6, .presenceCA1610_2, .knownFalseCA1610_4, .noUniformChangeCA1610_6,
  .recordingCA1611, .feeWithoutLimit800CA1611_6, .paidConflictCA1612_5, .governmentReviewCA1615, .countyCreatesCA1620,
  .boardsCA1621, .originalDrawCA1622, .appointCA1623_1, .recuseCA1624_2, .removalCA1625,
  .increaseBoardsCA1626_1, .endBoardsCA1626, .clerkCA1628, .localOfficerCA1636, .legalCounselCA1638,
  .recommendCA1639, .informBindingCA1640, .extendedCA1641_2, .transmitPanelCA1644, .oneUnitCA1645_5,
  .applyChangesCA1646_1, .verifiedCA1647, .showBoardCA1648, .sendCA1649, .auditorPenaltyCA1650,
  .unsecuredRollCA1651, .technicalCA1717, .authorityCA1718, .countyChargeCA1719, .noDelegationCA1720,
  .soleRoutesCA1721, .uniformRulesCA1752_2, .defaultArticlesCA1752_3, .supervisorExclusionCA1753_2, .superiorWhereCA1753_3,
  .accessionCA1755, .mirrorMethodsCA1816, .correctNowCA1841, .fullRollCA2051, .publicPropertyCA2056,
  .excludeWaterRightsCA2125, .rollOrderCA2152_5, .parcelSecurityCA2187, .otherOwnerCA2188_1, .sameLandCA2188,
  .condoCA2188_3, .stateBilledCA2189_1, .clearanceCA2189_8, .veteransBoardCA2190_1, .interestItselfCA2190_2,
  .noRecordCA2191_10, .statePriorityCA2192_1, .officerProceedsCA2192_2, .definitionsCA2201, .adValoremCA2202,
  .classifiedCA2204, .judicialCA2205, .federalCostsCA2206, .ballotCostsCA2206_5, .legislatedCA2210,
  .livingCA2212, .rateDefinitionCA2213, .salesDefinitionCA2214, .specialCA2215, .deemedSpecialCA2216,
  .reviewBudgetCA2230_5, .reduceNextCA2237_4, .articleAppliesCA2240, .financeHearingCA2242, .estimatedYearsCA2243,
  .floorCA2244, .detentionCA2246_2, .outsideLimitCA2260, .adjust135CA2260_5, .countyBaseCA2261,
  .auditTransferCA2261_2, .successorCA2262_2]
end TaxLaw.SingleDecisionsRecordedEqualizationLaw

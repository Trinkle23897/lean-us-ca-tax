import TaxLaw.SingleDecisionsRules
namespace TaxLaw.SingleDecisionsLaw
open Lean
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedValuationCode : RecordedValuationQuestion → Code
  | .carrierCA1016 .. => .carrierCA1016
  | .contentCA1021 .. => .contentCA1021
  | .transitPenaltyCA1022 .. => .transitPenaltyCA1022
  | .crossingCA1136 .. => .crossingCA1136
  | .outsideDocumentationCA1138 .. => .outsideDocumentationCA1138
  | .faaCA1150 .. => .faaCA1150
  | .federalLimitCA1156 .. => .federalLimitCA1156
  | .missingHeirCA982_1 .. => .missingHeirCA982_1
  | .litigatedCA983 .. => .litigatedCA983
  | .tollRoadCA984 .. => .tollRoadCA984
  | .artistCA986 .. => .artistCA986
  | .localOutsideCA987 .. => .localOutsideCA987
  | .noPawnbrokerCA989 .. => .noPawnbrokerCA989
  | .migratoryCA990 .. => .migratoryCA990
  | .preserveSettlementCA401_12 .. => .preserveSettlementCA401_12
  | .boardDataCA401_5 .. => .boardDataCA401_5
  | .cultivationCA402 .. => .cultivationCA402
  | .mustRecordCA402_2 .. => .mustRecordCA402_2
  | .healthLimitsCA402_3 .. => .healthLimitsCA402_3
  | .landPatentCA403 .. => .landPatentCA403
  | .locationCA404 .. => .locationCA404
  | .periodicCA405_5 .. => .periodicCA405_5
  | .statisticsCA407 .. => .statisticsCA407
  | .coverageCA601 .. => .coverageCA601
  | .splitCA607 .. => .splitCA607
  | .entryCA607_5 .. => .entryCA607_5
  | .sameAssesseeCA608 .. => .sameAssesseeCA608
  | .improvementLiabilityCA609 .. => .improvementLiabilityCA609
  | .absentOwnerCA611 .. => .absentOwnerCA611
  | .representativeCA612 .. => .representativeCA612
  | .entryDefaultCA614 .. => .entryDefaultCA614
  | .indexToCollectorCA615 .. => .indexToCollectorCA615
  | .giveAuditorCA617 .. => .giveAuditorCA617
  | .alternativeLayoutCA618 .. => .alternativeLayoutCA618
  | .leaseCA623 .. => .leaseCA623
  | .officialInspectionCA646 .. => .officialInspectionCA646

theorem recordedValuation_every_paragraph (x : RecordedValuationQuestion) :
    coveredRows (recordedValuationPlan x) (recordedValuationCode x).words ∧
    consequence ⟨recordedValuationCode x,some true,.recordedValuation x⟩ = .effect (.recordedValuation (decidePlan (recordedValuationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedValuationFrom648Code : RecordedValuationFrom648Question → Code
  | .unsecuredDescriptionCA648 .. => .unsecuredDescriptionCA648
  | .copiesCA649 .. => .copiesCA649
  | .limitedAppraiserCA673 .. => .limitedAppraiserCA673
  | .limitedAnalystCA677 .. => .limitedAnalystCA677
  | .interimAnalystCA678 .. => .interimAnalystCA678
  | .canPrepareCA679 .. => .canPrepareCA679
  | .optInCA680 .. => .optInCA680
  | .agEasementCA422_5 .. => .agEasementCA422_5
  | .mustUse435CA423_9 .. => .mustUse435CA423_9
  | .mayModifyCA424 .. => .mayModifyCA424
  | .mayIncludeMineralsCA427 .. => .mayIncludeMineralsCA427
  | .noResidenceCA428 .. => .noResidenceCA428
  | .bearingCropsCA429 .. => .bearingCropsCA429
  | .bestAgUseCA430 .. => .bestAgUseCA430
  | .priorSubmissionCA430_5 .. => .priorSubmissionCA430_5
  | .designationCA433 .. => .designationCA433
  | .provisionalGradingCA434 .. => .provisionalGradingCA434
  | .advisoryCA434_2 .. => .advisoryCA434_2
  | .exemptTreesCA436 .. => .exemptTreesCA436
  | .qualifiesCA439_1 .. => .qualifiesCA439_1
  | .restrictionCA439 .. => .restrictionCA439
  | .historicRecordCA439_4 .. => .historicRecordCA439_4
  | .exteriorCA5304 .. => .exteriorCA5304
  | .guideValueCA5363 .. => .guideValueCA5363
  | .reviewCommercialCA5364 .. => .reviewCommercialCA5364
  | .ownerStatementCA5365 .. => .ownerStatementCA5365
  | .airportOwnerCA5366 .. => .airportOwnerCA5366
  | .movementsCA5368 .. => .movementsCA5368
  | .equalSchoolCA5454 .. => .equalSchoolCA5454
  | .educationCA5455 .. => .educationCA5455
  | .uniformHorseCA5701 .. => .uniformHorseCA5701
  | .personCA5704 .. => .personCA5704
  | .yearDaysCA5706 .. => .yearDaysCA5706
  | .priorYearCA5707 .. => .priorYearCA5707
  | .maleCA5710 .. => .maleCA5710
  | .broodCA5711 .. => .broodCA5711

theorem recordedValuationFrom648_every_paragraph (x : RecordedValuationFrom648Question) :
    coveredRows (recordedValuationFrom648Plan x) (recordedValuationFrom648Code x).words ∧
    consequence ⟨recordedValuationFrom648Code x,some true,.recordedValuationFrom648 x⟩ = .effect (.recordedValuationFrom648 (decidePlan (recordedValuationFrom648Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedValuationFrom5712Code : RecordedValuationFrom5712Question → Code
  | .noFoalCA5712 .. => .noFoalCA5712
  | .stakesWinnerCA5713 .. => .stakesWinnerCA5713
  | .stakesProducerCA5714 .. => .stakesProducerCA5714
  | .stakesYoungCA5715 .. => .stakesYoungCA5715
  | .youngYearCA5716 .. => .youngYearCA5716
  | .currentFoalCA5716_5 .. => .currentFoalCA5716_5
  | .threeDaysCA5719 .. => .threeDaysCA5719
  | .immediateCA5764 .. => .immediateCA5764
  | .periodCA5766 .. => .periodCA5766
  | .filingPenaltyCA5767 .. => .filingPenaltyCA5767
  | .businessBooksCA5768 .. => .businessBooksCA5768
  | .transferTaxCA5783 .. => .transferTaxCA5783
  | .homeBasisCA5804 .. => .homeBasisCA5804
  | .generalRulesCA5810 .. => .generalRulesCA5810
  | .resaleCA5815 .. => .resaleCA5815
  | .newTitlesCA5841 .. => .newTitlesCA5841
  | .exchangeCA5842 .. => .exchangeCA5842
  | .appraiserCA5907 .. => .appraiserCA5907
  | .historicReportCA5910 .. => .historicReportCA5910
  | .contextCA101 .. => .contextCA101
  | .machineCA109_5 .. => .machineCA109_5
  | .platCA116 .. => .platCA116
  | .sittingCA119 .. => .sittingCA119
  | .revenueDistrictCA122 .. => .revenueDistrictCA122
  | .currentRollCA125 .. => .currentRollCA125
  | .rollEntriesCA136 .. => .rollEntriesCA136
  | .regulationSalesCA158 .. => .regulationSalesCA158
  | .toAgencyCA175 .. => .toAgencyCA175
  | .reportChangeCA90 .. => .reportChangeCA90

theorem recordedValuationFrom5712_every_paragraph (x : RecordedValuationFrom5712Question) :
    coveredRows (recordedValuationFrom5712Plan x) (recordedValuationFrom5712Code x).words ∧
    consequence ⟨recordedValuationFrom5712Code x,some true,.recordedValuationFrom5712 x⟩ = .effect (.recordedValuationFrom5712 (decidePlan (recordedValuationFrom5712Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .carrierCA1016 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.carrierCA1016 true true true)
  | .contentCA1021 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.contentCA1021 true true true true)
  | .transitPenaltyCA1022 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.transitPenaltyCA1022 true)
  | .crossingCA1136 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.crossingCA1136 true true 125)
  | .outsideDocumentationCA1138 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.outsideDocumentationCA1138 true true true)
  | .faaCA1150 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.faaCA1150 true true true)
  | .federalLimitCA1156 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.federalLimitCA1156 true true)
  | .missingHeirCA982_1 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.missingHeirCA982_1 true true)
  | .litigatedCA983 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.litigatedCA983 true true "Oak County")
  | .tollRoadCA984 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.tollRoadCA984 true 125 3)
  | .artistCA986 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.artistCA986 true true true 125)
  | .localOutsideCA987 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.localOutsideCA987 true true true)
  | .noPawnbrokerCA989 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.noPawnbrokerCA989 true false)
  | .migratoryCA990 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.migratoryCA990 true true true)
  | .preserveSettlementCA401_12 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.preserveSettlementCA401_12 true true true)
  | .boardDataCA401_5 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.boardDataCA401_5 true true true true true)
  | .cultivationCA402 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.cultivationCA402 true true 125 125)
  | .mustRecordCA402_2 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.mustRecordCA402_2 true true)
  | .healthLimitsCA402_3 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.healthLimitsCA402_3 true "Oak County")
  | .landPatentCA403 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.landPatentCA403 true true 125 125)
  | .locationCA404 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.locationCA404 true true 15000)
  | .periodicCA405_5 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.periodicCA405_5 true true)
  | .statisticsCA407 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.statisticsCA407 3)
  | .coverageCA601 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.coverageCA601 [125] [125])
  | .splitCA607 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.splitCA607 125 125)
  | .entryCA607_5 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.entryCA607_5 true "Oak County")
  | .sameAssesseeCA608 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.sameAssesseeCA608 true true)
  | .improvementLiabilityCA609 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.improvementLiabilityCA609 true true 125)
  | .absentOwnerCA611 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.absentOwnerCA611 (some "Oak County") true (some "Oak County"))
  | .representativeCA612 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.representativeCA612 true true true)
  | .entryDefaultCA614 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.entryDefaultCA614 true ⟨2025,4,16⟩)
  | .indexToCollectorCA615 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.indexToCollectorCA615 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .giveAuditorCA617 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.giveAuditorCA617 true true)
  | .alternativeLayoutCA618 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.alternativeLayoutCA618 true true)
  | .leaseCA623 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.leaseCA623 true true 3)
  | .officialInspectionCA646 => interpretationOf library recordedValuationCode recordedValuationPlan
      .recordedValuation .recordedValuation recordedValuation_every_paragraph (.officialInspectionCA646 true true)
  | .unsecuredDescriptionCA648 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.unsecuredDescriptionCA648 true true 3 true)
  | .copiesCA649 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.copiesCA649 true true 15000)
  | .limitedAppraiserCA673 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.limitedAppraiserCA673 true true true 3)
  | .limitedAnalystCA677 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.limitedAnalystCA677 true true true 3)
  | .interimAnalystCA678 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.interimAnalystCA678 true true true 3)
  | .canPrepareCA679 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.canPrepareCA679 true false)
  | .optInCA680 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.optInCA680 true true)
  | .agEasementCA422_5 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.agEasementCA422_5 true true)
  | .mustUse435CA423_9 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.mustUse435CA423_9 true false)
  | .mayModifyCA424 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.mayModifyCA424 true true true)
  | .mayIncludeMineralsCA427 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.mayIncludeMineralsCA427 true true)
  | .noResidenceCA428 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.noResidenceCA428 true true true)
  | .bearingCropsCA429 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.bearingCropsCA429 true true true 125 125)
  | .bestAgUseCA430 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.bestAgUseCA430 true true false)
  | .priorSubmissionCA430_5 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.priorSubmissionCA430_5 ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .designationCA433 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.designationCA433 true "Oak County")
  | .provisionalGradingCA434 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.provisionalGradingCA434 true 125 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .advisoryCA434_2 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.advisoryCA434_2 3 true)
  | .exemptTreesCA436 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.exemptTreesCA436 125 true true true)
  | .qualifiesCA439_1 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.qualifiesCA439_1 true true)
  | .restrictionCA439 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.restrictionCA439 true true)
  | .historicRecordCA439_4 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.historicRecordCA439_4 ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .exteriorCA5304 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.exteriorCA5304 true true)
  | .guideValueCA5363 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.guideValueCA5363 true false)
  | .reviewCommercialCA5364 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.reviewCommercialCA5364 true true true)
  | .ownerStatementCA5365 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.ownerStatementCA5365 true)
  | .airportOwnerCA5366 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.airportOwnerCA5366 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .movementsCA5368 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.movementsCA5368 true)
  | .equalSchoolCA5454 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.equalSchoolCA5454 true 125)
  | .educationCA5455 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.educationCA5455 true true)
  | .uniformHorseCA5701 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.uniformHorseCA5701 true)
  | .personCA5704 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.personCA5704 true true true)
  | .yearDaysCA5706 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.yearDaysCA5706 2025)
  | .priorYearCA5707 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.priorYearCA5707 125)
  | .maleCA5710 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.maleCA5710 2025)
  | .broodCA5711 => interpretationOf library recordedValuationFrom648Code recordedValuationFrom648Plan
      .recordedValuationFrom648 .recordedValuationFrom648 recordedValuationFrom648_every_paragraph (.broodCA5711 true 3)
  | .noFoalCA5712 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.noFoalCA5712 true 3)
  | .stakesWinnerCA5713 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.stakesWinnerCA5713 true true true)
  | .stakesProducerCA5714 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.stakesProducerCA5714 true true true)
  | .stakesYoungCA5715 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.stakesYoungCA5715 125 true true)
  | .youngYearCA5716 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.youngYearCA5716 125 2025)
  | .currentFoalCA5716_5 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.currentFoalCA5716_5 125 2025)
  | .threeDaysCA5719 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.threeDaysCA5719 3)
  | .immediateCA5764 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.immediateCA5764 true 125)
  | .periodCA5766 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.periodCA5766 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .filingPenaltyCA5767 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.filingPenaltyCA5767 true true 15000 15000)
  | .businessBooksCA5768 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.businessBooksCA5768 true true true)
  | .transferTaxCA5783 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.transferTaxCA5783 true 125)
  | .homeBasisCA5804 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.homeBasisCA5804 125 125)
  | .generalRulesCA5810 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.generalRulesCA5810 true)
  | .resaleCA5815 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.resaleCA5815 true true true true true)
  | .newTitlesCA5841 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.newTitlesCA5841 ⟨2025,4,16⟩)
  | .exchangeCA5842 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.exchangeCA5842 true true)
  | .appraiserCA5907 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.appraiserCA5907 true true)
  | .historicReportCA5910 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.historicReportCA5910 ⟨2025,4,16⟩)
  | .contextCA101 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.contextCA101 true)
  | .machineCA109_5 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.machineCA109_5 true)
  | .platCA116 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.platCA116 true)
  | .sittingCA119 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.sittingCA119 true)
  | .revenueDistrictCA122 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.revenueDistrictCA122 true)
  | .currentRollCA125 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.currentRollCA125 true)
  | .rollEntriesCA136 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.rollEntriesCA136 true)
  | .regulationSalesCA158 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.regulationSalesCA158 true)
  | .toAgencyCA175 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.toAgencyCA175 ⟨2025,4,16⟩ ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) true)
  | .reportChangeCA90 => interpretationOf library recordedValuationFrom5712Code recordedValuationFrom5712Plan
      .recordedValuationFrom5712 .recordedValuationFrom5712 recordedValuationFrom5712_every_paragraph (.reportChangeCA90 true)

def catalog : List Code := [
  .carrierCA1016, .contentCA1021, .transitPenaltyCA1022, .crossingCA1136, .outsideDocumentationCA1138,
  .faaCA1150, .federalLimitCA1156, .missingHeirCA982_1, .litigatedCA983, .tollRoadCA984,
  .artistCA986, .localOutsideCA987, .noPawnbrokerCA989, .migratoryCA990, .preserveSettlementCA401_12,
  .boardDataCA401_5, .cultivationCA402, .mustRecordCA402_2, .healthLimitsCA402_3, .landPatentCA403,
  .locationCA404, .periodicCA405_5, .statisticsCA407, .coverageCA601, .splitCA607,
  .entryCA607_5, .sameAssesseeCA608, .improvementLiabilityCA609, .absentOwnerCA611, .representativeCA612,
  .entryDefaultCA614, .indexToCollectorCA615, .giveAuditorCA617, .alternativeLayoutCA618, .leaseCA623,
  .officialInspectionCA646, .unsecuredDescriptionCA648, .copiesCA649, .limitedAppraiserCA673, .limitedAnalystCA677,
  .interimAnalystCA678, .canPrepareCA679, .optInCA680, .agEasementCA422_5, .mustUse435CA423_9,
  .mayModifyCA424, .mayIncludeMineralsCA427, .noResidenceCA428, .bearingCropsCA429, .bestAgUseCA430,
  .priorSubmissionCA430_5, .designationCA433, .provisionalGradingCA434, .advisoryCA434_2, .exemptTreesCA436,
  .qualifiesCA439_1, .restrictionCA439, .historicRecordCA439_4, .exteriorCA5304, .guideValueCA5363,
  .reviewCommercialCA5364, .ownerStatementCA5365, .airportOwnerCA5366, .movementsCA5368, .equalSchoolCA5454,
  .educationCA5455, .uniformHorseCA5701, .personCA5704, .yearDaysCA5706, .priorYearCA5707,
  .maleCA5710, .broodCA5711, .noFoalCA5712, .stakesWinnerCA5713, .stakesProducerCA5714,
  .stakesYoungCA5715, .youngYearCA5716, .currentFoalCA5716_5, .threeDaysCA5719, .immediateCA5764,
  .periodCA5766, .filingPenaltyCA5767, .businessBooksCA5768, .transferTaxCA5783, .homeBasisCA5804,
  .generalRulesCA5810, .resaleCA5815, .newTitlesCA5841, .exchangeCA5842, .appraiserCA5907,
  .historicReportCA5910, .contextCA101, .machineCA109_5, .platCA116, .sittingCA119,
  .revenueDistrictCA122, .currentRollCA125, .rollEntriesCA136, .regulationSalesCA158, .toAgencyCA175,
  .reportChangeCA90]
end TaxLaw.SingleDecisionsLaw

import TaxLaw.SingleDecisionsRecordedPropertyReliefRules
namespace TaxLaw.SingleDecisionsRecordedPropertyReliefLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedPropertyReliefCode : RecordedPropertyReliefQuestion → Code
  | .otherOathCA253 .. => .otherOathCA253
  | .translationCA255_8 .. => .translationCA255_8
  | .waivedCA260 .. => .waivedCA260
  | .overseasCA273 .. => .overseasCA273
  | .sendReminderCA278 .. => .sendReminderCA278
  | .presumptionCA201 .. => .presumptionCA201
  | .parksCA201_7 .. => .parksCA201_7
  | .pupilsCA202_6 .. => .pupilsCA202_6
  | .ucPersonalCA202_7 .. => .ucPersonalCA202_7
  | .attributionCA203_1 .. => .attributionCA203_1
  | .cemeteryScopeCA204 .. => .cemeteryScopeCA204
  | .churchScopeCA206 .. => .churchScopeCA206
  | .worshipLeaseTwelfthsCA206_2 .. => .worshipLeaseTwelfthsCA206_2
  | .vesselCA209 .. => .vesselCA209
  | .duringConstructionCA209_5 .. => .duringConstructionCA209_5
  | .veteransCA215 .. => .veteransCA215
  | .protectedBingoCA215_2 .. => .protectedBingoCA215_2
  | .programmingCA215_5 .. => .programmingCA215_5
  | .blindStandCA216 .. => .blindStandCA216
  | .serviceOnlyCA220 .. => .serviceOnlyCA220
  | .zooCA222 .. => .zooCA222
  | .groundsCA222_5 .. => .groundsCA222_5
  | .seedCA234 .. => .seedCA234
  | .contextCA20801 .. => .contextCA20801
  | .propertyTaxesCA20807 .. => .propertyTaxesCA20807
  | .resolutionCA20810 .. => .resolutionCA20810
  | .feeCA20820 .. => .feeCA20820
  | .fundCA20822 .. => .fundCA20822
  | .lateChargesCA20824 .. => .lateChargesCA20824
  | .returnExcessCA20825 .. => .returnExcessCA20825
  | .sitesCA214_1 .. => .sitesCA214_1
  | .hospitalNeedsCA214_11 .. => .hospitalNeedsCA214_11
  | .redevelopFourthsCA214_13 .. => .redevelopFourthsCA214_13
  | .belowCollegeCA214_4 .. => .belowCollegeCA214_4
  | .physiciansCA214_7 .. => .physiciansCA214_7

theorem recordedPropertyRelief_every_paragraph (x : RecordedPropertyReliefQuestion) :
    coveredRows (recordedPropertyReliefPlan x) (recordedPropertyReliefCode x).words ∧
    consequence ⟨recordedPropertyReliefCode x,some true,.recordedPropertyRelief x⟩ = .effect (.recordedPropertyRelief (decidePlan (recordedPropertyReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedRollCode : RecordedRollQuestion → Code
  | .fallbackCA1252 .. => .fallbackCA1252
  | .generalFundCA1253 .. => .generalFundCA1253
  | .privateLandCA1255 .. => .privateLandCA1255
  | .officerBondCA1361 .. => .officerBondCA1361
  | .taxpayerAffidavitCA1362 .. => .taxpayerAffidavitCA1362
  | .forfeitCA1366 .. => .forfeitCA1366
  | .byfederalCA322 .. => .byfederalCA322
  | .bygrantCA323 .. => .bygrantCA323
  | .bycityCA324 .. => .bycityCA324
  | .byofficialCA325 .. => .byofficialCA325
  | .byunofficialCA326 .. => .byunofficialCA326
  | .digitalCA327_1 .. => .digitalCA327_1
  | .subdivideCA327_5 .. => .subdivideCA327_5
  | .byotherCA328 .. => .byotherCA328
  | .localAgencyCA412 .. => .localAgencyCA412
  | .duplicateCA443_1 .. => .duplicateCA443_1
  | .costCA445 .. => .costCA445
  | .protectedInfoCA451 .. => .protectedInfoCA451
  | .countyOathCA453 .. => .countyOathCA453
  | .cannotCombineCA455 .. => .cannotCombineCA455
  | .mustCiteCA457 .. => .mustCiteCA457
  | .parcelLimitCA458 .. => .parcelLimitCA458
  | .surveyLienCA459 .. => .surveyLienCA459
  | .estimateAbsentCA460 .. => .estimateAbsentCA460
  | .falseStatementCA461 .. => .falseStatementCA461
  | .courtOrderAvailableCA468 .. => .courtOrderAvailableCA468
  | .wrongfullyLowCA502 .. => .wrongfullyLowCA502
  | .lowAssessmentCA531_9 .. => .lowAssessmentCA531_9
  | .cannotEnjoinCA4807 .. => .cannotEnjoinCA4807
  | .disabledVeteranCA4831_1 .. => .disabledVeteranCA4831_1
  | .ownerClericalCA4831_5 .. => .ownerClericalCA4831_5
  | .smallClericalCA4832_1 .. => .smallClericalCA4832_1
  | .controllerDeadlineCA4832 .. => .controllerDeadlineCA4832
  | .clericalDelinquentCA4834_5 .. => .clericalDelinquentCA4834_5
  | .consentNecessaryCA4835 .. => .consentNecessaryCA4835
  | .dateAndChangeCA4837 .. => .dateAndChangeCA4837

theorem recordedRoll_every_paragraph (x : RecordedRollQuestion) :
    coveredRows (recordedRollPlan x) (recordedRollCode x).words ∧
    consequence ⟨recordedRollCode x,some true,.recordedRoll x⟩ = .effect (.recordedRoll (decidePlan (recordedRollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedRollFrom4839_1Code : RecordedRollFrom4839_1Question → Code
  | .erroneousAgainCA4839_1 .. => .erroneousAgainCA4839_1
  | .stateClericalCA4876 .. => .stateClericalCA4876
  | .stateAuditCA4876_5 .. => .stateAuditCA4876_5
  | .hearIncreaseCA4877 .. => .hearIncreaseCA4877
  | .boardRecordCA4878 .. => .boardRecordCA4878
  | .notifyAuditorCA4879 .. => .notifyAuditorCA4879
  | .preserveCA4880 .. => .preserveCA4880
  | .demandHearing0CA4914 .. => .demandHearing0CA4914
  | .demandHearing1CA4923 .. => .demandHearing1CA4923
  | .unenforceableCA4946 .. => .unenforceableCA4946
  | .cityTaxCA4986_2 .. => .cityTaxCA4986_2
  | .publicForeclosureCA4986_3 .. => .publicForeclosureCA4986_3
  | .recommendCA4986_4 .. => .recommendCA4986_4
  | .needsComplianceCA4987 .. => .needsComplianceCA4987
  | .againCA4990 .. => .againCA4990
  | .quietLienCA4990_3 .. => .quietLienCA4990_3
  | .enterBoardCA5012 .. => .enterBoardCA5012
  | .sendNoticeCA5013 .. => .sendNoticeCA5013
  | .countyRecordsCA5014 .. => .countyRecordsCA5014
  | .stateLandCA5026 .. => .stateLandCA5026
  | .deedUnaffectedCA5027 .. => .deedUnaffectedCA5027
  | .includedAtAuctionCA5028 .. => .includedAtAuctionCA5028
  | .continuesCA5064 .. => .continuesCA5064
  | .lieuCA5071 .. => .lieuCA5071
  | .commissionProofCA5072 .. => .commissionProofCA5072
  | .toPriceCA5083 .. => .toPriceCA5083
  | .noFiscalTaxCA5085 .. => .noFiscalTaxCA5085
  | .collectFromTransferorCA5087 .. => .collectFromTransferorCA5087
  | .minorCA5089 .. => .minorCA5089
  | .annualCA721 .. => .annualCA721
  | .stateValueCA722 .. => .stateValueCA722
  | .unitElectionCA723 .. => .unitElectionCA723
  | .businessDayCA724 .. => .businessDayCA724
  | .phoneCA725 .. => .phoneCA725
  | .requiredPetitionCA741 .. => .requiredPetitionCA741
  | .leadCA742 .. => .leadCA742

theorem recordedRollFrom4839_1_every_paragraph (x : RecordedRollFrom4839_1Question) :
    coveredRows (recordedRollFrom4839_1Plan x) (recordedRollFrom4839_1Code x).words ∧
    consequence ⟨recordedRollFrom4839_1Code x,some true,.recordedRollFrom4839_1 x⟩ = .effect (.recordedRollFrom4839_1 (decidePlan (recordedRollFrom4839_1Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedRollFrom743Code : RecordedRollFrom743Question → Code
  | .deliberationsCA743 .. => .deliberationsCA743
  | .allocationHearingCA748 .. => .allocationHearingCA748
  | .decisionCA749 .. => .decisionCA749
  | .correctAfterRollCA758 .. => .correctAfterRollCA758
  | .specificAnswerCA827 .. => .specificAnswerCA827
  | .makeAvailableCA828 .. => .makeAvailableCA828
  | .demandFromAssessorCA831 .. => .demandFromAssessorCA831
  | .assistanceCA832 .. => .assistanceCA832
  | .retentionCA834 .. => .retentionCA834
  | .escapedLienCA861 .. => .escapedLienCA861
  | .misallocationCA865 .. => .misallocationCA865
  | .consentCA868 .. => .consentCA868

theorem recordedRollFrom743_every_paragraph (x : RecordedRollFrom743Question) :
    coveredRows (recordedRollFrom743Plan x) (recordedRollFrom743Code x).words ∧
    consequence ⟨recordedRollFrom743Code x,some true,.recordedRollFrom743 x⟩ = .effect (.recordedRollFrom743 (decidePlan (recordedRollFrom743Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .otherOathCA253 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.otherOathCA253 true true true)
  | .translationCA255_8 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.translationCA255_8 125 125)
  | .waivedCA260 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.waivedCA260 true false)
  | .overseasCA273 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.overseasCA273 true)
  | .sendReminderCA278 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.sendReminderCA278 true false)
  | .presumptionCA201 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.presumptionCA201 true true false)
  | .parksCA201_7 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.parksCA201_7 true true true)
  | .pupilsCA202_6 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.pupilsCA202_6 true true)
  | .ucPersonalCA202_7 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.ucPersonalCA202_7 true true true)
  | .attributionCA203_1 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.attributionCA203_1 true true)
  | .cemeteryScopeCA204 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.cemeteryScopeCA204 true false)
  | .churchScopeCA206 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.churchScopeCA206 true true)
  | .worshipLeaseTwelfthsCA206_2 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.worshipLeaseTwelfthsCA206_2 true true 125 3)
  | .vesselCA209 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.vesselCA209 125 true false)
  | .duringConstructionCA209_5 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.duringConstructionCA209_5 125 125 true true true)
  | .veteransCA215 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.veteransCA215 true true true true true)
  | .protectedBingoCA215_2 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.protectedBingoCA215_2 true true true true)
  | .programmingCA215_5 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.programmingCA215_5 true true true true true)
  | .blindStandCA216 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.blindStandCA216 true 125)
  | .serviceOnlyCA220 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.serviceOnlyCA220 true true false)
  | .zooCA222 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.zooCA222 true true true)
  | .groundsCA222_5 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.groundsCA222_5 true true true)
  | .seedCA234 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.seedCA234 true true true false)
  | .contextCA20801 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.contextCA20801 true)
  | .propertyTaxesCA20807 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.propertyTaxesCA20807 true 125 125)
  | .resolutionCA20810 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.resolutionCA20810 true true ⟨2025,4,16⟩)
  | .feeCA20820 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.feeCA20820 true true true true 125)
  | .fundCA20822 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.fundCA20822 true true true)
  | .lateChargesCA20824 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.lateChargesCA20824 true true 125 125)
  | .returnExcessCA20825 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.returnExcessCA20825 125 125)
  | .sitesCA214_1 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.sitesCA214_1 ⟨2025,4,16⟩ true)
  | .hospitalNeedsCA214_11 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.hospitalNeedsCA214_11 true true true)
  | .redevelopFourthsCA214_13 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.redevelopFourthsCA214_13 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) ⟨2025,4,16⟩ 15000)
  | .belowCollegeCA214_4 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.belowCollegeCA214_4 true 125 125)
  | .physiciansCA214_7 => interpretationOf library recordedPropertyReliefCode recordedPropertyReliefPlan
      .recordedPropertyRelief .recordedPropertyRelief recordedPropertyRelief_every_paragraph (.physiciansCA214_7 true false)
  | .fallbackCA1252 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.fallbackCA1252 true true 15000)
  | .generalFundCA1253 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.generalFundCA1253 true true 15000)
  | .privateLandCA1255 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.privateLandCA1255 true false)
  | .officerBondCA1361 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.officerBondCA1361 true true 15000)
  | .taxpayerAffidavitCA1362 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.taxpayerAffidavitCA1362 true true true)
  | .forfeitCA1366 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.forfeitCA1366 true true)
  | .byfederalCA322 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.byfederalCA322 true true true)
  | .bygrantCA323 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.bygrantCA323 true true true true)
  | .bycityCA324 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.bycityCA324 true true)
  | .byofficialCA325 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.byofficialCA325 true true)
  | .byunofficialCA326 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.byunofficialCA326 true true true)
  | .digitalCA327_1 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.digitalCA327_1 true true)
  | .subdivideCA327_5 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.subdivideCA327_5 true true true true)
  | .byotherCA328 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.byotherCA328 true true true)
  | .localAgencyCA412 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.localAgencyCA412 "Oak County" "Oak County")
  | .duplicateCA443_1 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.duplicateCA443_1 true true 2025)
  | .costCA445 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.costCA445 true true true)
  | .protectedInfoCA451 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.protectedInfoCA451 true false)
  | .countyOathCA453 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.countyOathCA453 true)
  | .cannotCombineCA455 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.cannotCombineCA455 true false)
  | .mustCiteCA457 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.mustCiteCA457 true 3 (some ⟨2025,4,16⟩))
  | .parcelLimitCA458 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.parcelLimitCA458 true)
  | .surveyLienCA459 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.surveyLienCA459 15000 true)
  | .estimateAbsentCA460 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.estimateAbsentCA460 true false)
  | .falseStatementCA461 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.falseStatementCA461 true true true)
  | .courtOrderAvailableCA468 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.courtOrderAvailableCA468 true true true)
  | .wrongfullyLowCA502 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.wrongfullyLowCA502 true true true)
  | .lowAssessmentCA531_9 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.lowAssessmentCA531_9 true 15000 15000)
  | .cannotEnjoinCA4807 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.cannotEnjoinCA4807 true true)
  | .disabledVeteranCA4831_1 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.disabledVeteranCA4831_1 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .ownerClericalCA4831_5 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.ownerClericalCA4831_5 true true true true)
  | .smallClericalCA4832_1 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.smallClericalCA4832_1 true 125 true)
  | .controllerDeadlineCA4832 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.controllerDeadlineCA4832 true false)
  | .clericalDelinquentCA4834_5 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.clericalDelinquentCA4834_5 true false)
  | .consentNecessaryCA4835 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.consentNecessaryCA4835 125 125)
  | .dateAndChangeCA4837 => interpretationOf library recordedRollCode recordedRollPlan
      .recordedRoll .recordedRoll recordedRoll_every_paragraph (.dateAndChangeCA4837 ⟨2025,4,16⟩ "Oak County")
  | .erroneousAgainCA4839_1 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.erroneousAgainCA4839_1 true true)
  | .stateClericalCA4876 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.stateClericalCA4876 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ (some ⟨2025,4,16⟩))
  | .stateAuditCA4876_5 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.stateAuditCA4876_5 true ⟨2025,4,16⟩ ⟨2025,4,16⟩ (some ⟨2025,4,16⟩))
  | .hearIncreaseCA4877 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.hearIncreaseCA4877 true true 3)
  | .boardRecordCA4878 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.boardRecordCA4878 ⟨2025,4,16⟩ "Oak County")
  | .notifyAuditorCA4879 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.notifyAuditorCA4879 "Oak County")
  | .preserveCA4880 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.preserveCA4880 true true)
  | .demandHearing0CA4914 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.demandHearing0CA4914 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true true)
  | .demandHearing1CA4923 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.demandHearing1CA4923 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true true)
  | .unenforceableCA4946 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.unenforceableCA4946 true true true true)
  | .cityTaxCA4986_2 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.cityTaxCA4986_2 true true true true)
  | .publicForeclosureCA4986_3 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.publicForeclosureCA4986_3 true true true true true true true true)
  | .recommendCA4986_4 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.recommendCA4986_4 true true true)
  | .needsComplianceCA4987 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.needsComplianceCA4987 true false)
  | .againCA4990 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.againCA4990 true true true)
  | .quietLienCA4990_3 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.quietLienCA4990_3 true true)
  | .enterBoardCA5012 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.enterBoardCA5012 ⟨2025,4,16⟩ "Oak County")
  | .sendNoticeCA5013 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.sendNoticeCA5013 "Oak County")
  | .countyRecordsCA5014 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.countyRecordsCA5014 true true true)
  | .stateLandCA5026 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.stateLandCA5026 true true true true)
  | .deedUnaffectedCA5027 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.deedUnaffectedCA5027 true true)
  | .includedAtAuctionCA5028 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.includedAtAuctionCA5028 true true false)
  | .continuesCA5064 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.continuesCA5064 15000)
  | .lieuCA5071 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.lieuCA5071 true ⟨2025,4,16⟩ 125 ⟨2025,4,16⟩)
  | .commissionProofCA5072 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.commissionProofCA5072 true 125)
  | .toPriceCA5083 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.toPriceCA5083 true true)
  | .noFiscalTaxCA5085 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.noFiscalTaxCA5085 true true 2025)
  | .collectFromTransferorCA5087 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.collectFromTransferorCA5087 true true 125)
  | .minorCA5089 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.minorCA5089 true 125)
  | .annualCA721 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.annualCA721 true true true)
  | .stateValueCA722 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.stateValueCA722 true 125 125)
  | .unitElectionCA723 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.unitElectionCA723 true true)
  | .businessDayCA724 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.businessDayCA724 ⟨2025,4,16⟩ [⟨2025,4,16⟩])
  | .phoneCA725 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.phoneCA725 3 true true)
  | .requiredPetitionCA741 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.requiredPetitionCA741 true true true)
  | .leadCA742 => interpretationOf library recordedRollFrom4839_1Code recordedRollFrom4839_1Plan
      .recordedRollFrom4839_1 .recordedRollFrom4839_1 recordedRollFrom4839_1_every_paragraph (.leadCA742 true true 3)
  | .deliberationsCA743 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.deliberationsCA743 true true true true true true)
  | .allocationHearingCA748 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.allocationHearingCA748 true true 3)
  | .decisionCA749 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.decisionCA749 true true true true true)
  | .correctAfterRollCA758 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.correctAfterRollCA758 3 3)
  | .specificAnswerCA827 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.specificAnswerCA827 [125] [125])
  | .makeAvailableCA828 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.makeAvailableCA828 true true true)
  | .demandFromAssessorCA831 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.demandFromAssessorCA831 true true true)
  | .assistanceCA832 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.assistanceCA832 true true)
  | .retentionCA834 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.retentionCA834 2025 true)
  | .escapedLienCA861 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.escapedLienCA861 true 125)
  | .misallocationCA865 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.misallocationCA865 true 125 125 2025)
  | .consentCA868 => interpretationOf library recordedRollFrom743Code recordedRollFrom743Plan
      .recordedRollFrom743 .recordedRollFrom743 recordedRollFrom743_every_paragraph (.consentCA868 ⟨2025,4,16⟩ ⟨2025,4,16⟩ ⟨2025,4,16⟩ true)

def catalog : List Code := [
  .otherOathCA253, .translationCA255_8, .waivedCA260, .overseasCA273, .sendReminderCA278,
  .presumptionCA201, .parksCA201_7, .pupilsCA202_6, .ucPersonalCA202_7, .attributionCA203_1,
  .cemeteryScopeCA204, .churchScopeCA206, .worshipLeaseTwelfthsCA206_2, .vesselCA209, .duringConstructionCA209_5,
  .veteransCA215, .protectedBingoCA215_2, .programmingCA215_5, .blindStandCA216, .serviceOnlyCA220,
  .zooCA222, .groundsCA222_5, .seedCA234, .contextCA20801, .propertyTaxesCA20807,
  .resolutionCA20810, .feeCA20820, .fundCA20822, .lateChargesCA20824, .returnExcessCA20825,
  .sitesCA214_1, .hospitalNeedsCA214_11, .redevelopFourthsCA214_13, .belowCollegeCA214_4, .physiciansCA214_7,
  .fallbackCA1252, .generalFundCA1253, .privateLandCA1255, .officerBondCA1361, .taxpayerAffidavitCA1362,
  .forfeitCA1366, .byfederalCA322, .bygrantCA323, .bycityCA324, .byofficialCA325,
  .byunofficialCA326, .digitalCA327_1, .subdivideCA327_5, .byotherCA328, .localAgencyCA412,
  .duplicateCA443_1, .costCA445, .protectedInfoCA451, .countyOathCA453, .cannotCombineCA455,
  .mustCiteCA457, .parcelLimitCA458, .surveyLienCA459, .estimateAbsentCA460, .falseStatementCA461,
  .courtOrderAvailableCA468, .wrongfullyLowCA502, .lowAssessmentCA531_9, .cannotEnjoinCA4807, .disabledVeteranCA4831_1,
  .ownerClericalCA4831_5, .smallClericalCA4832_1, .controllerDeadlineCA4832, .clericalDelinquentCA4834_5, .consentNecessaryCA4835,
  .dateAndChangeCA4837, .erroneousAgainCA4839_1, .stateClericalCA4876, .stateAuditCA4876_5, .hearIncreaseCA4877,
  .boardRecordCA4878, .notifyAuditorCA4879, .preserveCA4880, .demandHearing0CA4914, .demandHearing1CA4923,
  .unenforceableCA4946, .cityTaxCA4986_2, .publicForeclosureCA4986_3, .recommendCA4986_4, .needsComplianceCA4987,
  .againCA4990, .quietLienCA4990_3, .enterBoardCA5012, .sendNoticeCA5013, .countyRecordsCA5014,
  .stateLandCA5026, .deedUnaffectedCA5027, .includedAtAuctionCA5028, .continuesCA5064, .lieuCA5071,
  .commissionProofCA5072, .toPriceCA5083, .noFiscalTaxCA5085, .collectFromTransferorCA5087, .minorCA5089,
  .annualCA721, .stateValueCA722, .unitElectionCA723, .businessDayCA724, .phoneCA725,
  .requiredPetitionCA741, .leadCA742, .deliberationsCA743, .allocationHearingCA748, .decisionCA749,
  .correctAfterRollCA758, .specificAnswerCA827, .makeAvailableCA828, .demandFromAssessorCA831, .assistanceCA832,
  .retentionCA834, .escapedLienCA861, .misallocationCA865, .consentCA868]
end TaxLaw.SingleDecisionsRecordedPropertyReliefLaw

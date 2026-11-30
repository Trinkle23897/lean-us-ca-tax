import TaxLaw.CodeConstructionQuestions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open ByText (fromRule Deduction pending)
def findRule : Code → Question → Deduction Reply
 | .actTitle,.continuity x => fromRule .continuity (resolve (continuityRule "1") x) _ (continuity_cases "1" x)
 | .existingProvision,.continuity x => fromRule .continuity (resolve (continuityRule "2") x) _ (continuity_cases "2" x)
 | .officeAtCommencement,.continuity x => fromRule .continuity (resolve (continuityRule "3") x) _ (continuity_cases "3" x)
 | .pendingProceeding,.continuity x => fromRule .continuity (resolve (continuityRule "4") x) _ (continuity_cases "4" x)
 | .generalProvisions,.continuity x => fromRule .continuity (resolve (continuityRule "5") x) _ (continuity_cases "5" x)
 | .codeHeadings,.continuity x => fromRule .continuity (resolve (continuityRule "6") x) _ (continuity_cases "6" x)
 | .deputyMayAct,.continuity x => fromRule .continuity (resolve (continuityRule "7") x) _ (continuity_cases "7" x)
 | .incorporatedLaw,.continuity x => fromRule .continuity (resolve (continuityRule "9") x) _ (continuity_cases "9" x)
 | .informality,.continuity x => fromRule .continuity (resolve (continuityRule "24") x) _ (continuity_cases "24" x)
 | .ordinaryMail,.continuity x => fromRule .continuity (resolve (continuityRule "25") x) _ (continuity_cases "25" x)
 | .unseveredRemainder,.continuity x => fromRule .continuity (resolve (continuityRule "26") x) _ (continuity_cases "26" x)
 | .codeCommencement,.continuity x => fromRule .continuity (resolve (continuityRule "27") x) _ (continuity_cases "27" x)
 | .chooseCounty,.continuity x => fromRule .continuity (resolve (continuityRule "29") x) _ (continuity_cases "29" x)
 | .sisterState,.continuity x => fromRule .continuity (resolve (continuityRule "30") x) _ (continuity_cases "30" x)
 | .sueAcrossStates,.continuity x => fromRule .continuity (resolve (continuityRule "31") x) _ (continuity_cases "31" x)
 | .certifiedMail,.continuity x => fromRule .continuity (resolve (continuityRule "36") x) _ (continuity_cases "36" x)
 | .writtenRecord,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "8") x) _ (wordSense_cases "8" x)
 | .sectionReference,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "10") x) _ (wordSense_cases "10" x)
 | .tenseScope,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "11") x) _ (wordSense_cases "11" x)
 | .genderScope,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "12") x) _ (wordSense_cases "12" x)
 | .stateSpouse,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "12.2") x) _ (wordSense_cases "12.2" x)
 | .stateSpouse,.partnerReport x => fromRule .partnerReport (resolve (registeredPairRule "12.2") x) _ (registered_returns_exact "12.2" x)
 | .numberScope,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "13") x) _ (wordSense_cases "13" x)
 | .cityScope,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "14") x) _ (wordSense_cases "14" x)
 | .countyScope,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "15") x) _ (wordSense_cases "15" x)
 | .modalVerb,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "16") x) _ (wordSense_cases "16" x)
 | .affirmedOath,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "17") x) _ (wordSense_cases "17" x)
 | .signedMark,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "18") x) _ (wordSense_cases "18" x)
 | .civilPerson,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "19") x) _ (wordSense_cases "19" x)
 | .stateController,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "21") x) _ (wordSense_cases "21" x)
 | .localAuditor,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "22") x) _ (wordSense_cases "22" x)
 | .propertyAssessee,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "23") x) _ (wordSense_cases "23" x)
 | .partnershipScope,.wordSense x => fromRule .wordSense (resolve (wordSenseRule "28.5") x) _ (wordSense_cases "28.5" x)
 | .resolvingConflict,.titleTransition x => fromRule .titleTransition (resolve (titleTransitionRule "US:7852") x) _ (titleTransition_cases "US:7852" x)
 | .underOldTitle,.titleTransition x => fromRule .titleTransition (resolve (titleTransitionRule "US:7807") x) _ (titleTransition_cases "US:7807" x)
 | .federalDepositary,.titleTransition x => fromRule .titleTransition (resolve (titleTransitionRule "US:7808") x) _ (titleTransition_cases "US:7808" x)
 | .landRedemption,.titleTransition x => fromRule .titleTransition (resolve (titleTransitionRule "US:7810") x) _ (titleTransition_cases "US:7810" x)
 | .medicalMaterial,.localProcedure x => fromRule .localProcedure (resolve (localProcedureRule "33") x) _ (localProcedure_cases "33" x)
 | .mistakenPayment,.localProcedure x => fromRule .localProcedure (resolve (localProcedureRule "34") x) _ (localProcedure_cases "34" x)
 | .specialPopulation,.localProcedure x => fromRule .localProcedure (resolve (localProcedureRule "35") x) _ (localProcedure_cases "35" x)
 | .internetAndNewspaper,.localProcedure x => fromRule .localProcedure (resolve (localProcedureRule "36.5") x) _ (localProcedure_cases "36.5" x)
 | .readjustedCharge,.localProcedure x => fromRule .localProcedure (resolve (localProcedureRule "37") x) _ (localProcedure_cases "37" x)
 | .agencyRole,.boardPlan x => fromRule .boardPlan (resolve (boardPlanRule "20") x) _ (boardPlan_cases "20" x)
 | .transferredJob,.boardPlan x => fromRule .boardPlan (resolve (boardPlanRule "20.5") x) _ (boardPlan_cases "20.5" x)
 | .boardPrecedent,.boardPlan x => fromRule .boardPlan (resolve (boardPlanRule "40") x) _ (boardPlan_cases "40" x)
 | .newExpenditure,.boardPlan x => fromRule .boardPlan (resolve (boardPlanRule "41") x) _ (boardPlan_cases "41" x)
 | .consolidateAdministration,.mandatedStudies x => fromRule .mandatedStudies (resolve (mandatedStudiesRule "38") x) _ (mandatedStudies_cases "38" x)
 | .originalFilm840,.mandatedStudies x => fromRule .mandatedStudies (resolve (mandatedStudiesRule "38.7") x) _ (mandatedStudies_cases "38.7" x)
 | .originalFilm841,.mandatedStudies x => fromRule .mandatedStudies (resolve (mandatedStudiesRule "38.7") x) _ (mandatedStudies_cases "38.7" x)
 | .filmAndDiversity,.mandatedStudies x => fromRule .mandatedStudies (resolve (mandatedStudiesRule "38.9") x) _ (mandatedStudies_cases "38.9" x)
 | .historicCredits,.mandatedStudies x => fromRule .mandatedStudies (resolve (mandatedStudiesRule "38.10") x) _ (mandatedStudies_cases "38.10" x)
 | .replacementReturns,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18522") x) _ (amendedState_cases "18522" x)
 | .oldElection,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18523") x) _ (amendedState_cases "18523" x)
 | .deceasedAmendment,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18524") x) _ (amendedState_cases "18524" x)
 | .stateElectionBars,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18526") x) _ (amendedState_cases "18526" x)
 | .refundCodeDate,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18527") x) _ (amendedState_cases "18527" x)
 | .assessmentCodeDate,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18528") x) _ (amendedState_cases "18528" x)
 | .actualJointDate,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18529") x) _ (amendedState_cases "18529" x)
 | .largerJointBill,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18530") x) _ (amendedState_cases "18530" x)
 | .formerSeparate,.amendedState x => fromRule .amendedState (resolve (amendedStateRule "18531") x) _ (amendedState_cases "18531" x)
 | .federalFamily,.filingProfile x => fromRule .filingProfile (resolve (filingProfileRule "US:6013") x) _ (filingProfile_cases "US:6013" x)
 | .federalFamily,.partnerReport x => fromRule .partnerReport (resolve (registeredPairRule "US:6013") x) _ (registered_returns_exact "US:6013" x)
 | .stateFamily,.filingProfile x => fromRule .filingProfile (resolve (filingProfileRule "18521") x) _ (filingProfile_cases "18521" x)
 | .stateFamily,.partnerReport x => fromRule .partnerReport (resolve (registeredPairRule "18521") x) _ (registered_returns_exact "18521" x)
 | .commonYearEnd,.filingProfile x => fromRule .filingProfile (resolve (filingProfileRule "18531.5") x) _ (filingProfile_cases "18531.5" x)
 | .commonLiability,.filingProfile x => fromRule .filingProfile (resolve (filingProfileRule "18532") x) _ (filingProfile_cases "18532" x)
 | .innocentFederal,.spousalReview x => fromRule .spousalReview (resolve (spousalReviewRule "US:6015") x) _ (spousalReview_cases "US:6015" x)
 | .innocentState,.spousalReview x => fromRule .spousalReview (resolve (spousalReviewRule "18533") x) _ (spousalReview_cases "18533" x)
 | .partnerGroup,.groupReview x => fromRule .groupReview (resolve (groupReviewRule "18535") x) _ (groupReview_cases "18535" x)
 | .directorGroup,.groupReview x => fromRule .groupReview (resolve (groupReviewRule "18536") x) _ (groupReview_cases "18536" x)
 | .serviceGroup,.groupReview x => fromRule .groupReview (resolve (groupReviewRule "18537") x) _ (groupReview_cases "18537" x)
 | .stateIdNumber,.groupReview x => fromRule .groupReview (resolve (groupReviewRule "18624") x) _ (groupReview_cases "18624" x)
 | .reportIncome,.dutyReview x => fromRule .dutyReview (resolve (dutyReviewRule "US:6012") x) _ (dutyReview_cases "US:6012" x)
 | .reportIncome,.wageObligation x => fromRule .wageObligation (resolve (jointDutyRule "US:6012") x) _ (joint_wage_exact "US:6012" x)
 | .omitComputedTax,.dutyReview x => fromRule .dutyReview (resolve (dutyReviewRule "US:6014") x) _ (dutyReview_cases "US:6014" x)
 | .reportSelfEmployment,.dutyReview x => fromRule .dutyReview (resolve (dutyReviewRule "US:6017") x) _ (dutyReview_cases "US:6017" x)
 | .executorReports,.dutyReview x => fromRule .dutyReview (resolve (dutyReviewRule "US:6018") x) _ (dutyReview_cases "US:6018" x)
 | .annualGifts,.dutyReview x => fromRule .dutyReview (resolve (dutyReviewRule "US:6019") x) _ (dutyReview_cases "US:6019" x)
 | .stateIncomeReport,.taxpayerDuty x => fromRule .taxpayerDuty (resolve (taxpayerDutyRule "18501") x) _ (taxpayerDuty_cases "18501" x)
 | .stateIncomeReport,.wageObligation x => fromRule .wageObligation (resolve (jointDutyRule "18501") x) _ (joint_wage_exact "18501" x)
 | .reportForPrincipal,.taxpayerDuty x => fromRule .taxpayerDuty (resolve (taxpayerDutyRule "18505") x) _ (taxpayerDuty_cases "18505" x)
 | .reportDecedent,.taxpayerDuty x => fromRule .taxpayerDuty (resolve (taxpayerDutyRule "18505.3") x) _ (taxpayerDuty_cases "18505.3" x)
 | .reportIncapacity,.taxpayerDuty x => fromRule .taxpayerDuty (resolve (taxpayerDutyRule "18505.6") x) _ (taxpayerDuty_cases "18505.6" x)
 | .exemptTrustReturn,.taxpayerDuty x => fromRule .taxpayerDuty (resolve (taxpayerDutyRule "18506") x) _ (taxpayerDuty_cases "18506" x)
 | .severalFiduciaries,.taxpayerDuty x => fromRule .taxpayerDuty (resolve (taxpayerDutyRule "18508") x) _ (taxpayerDuty_cases "18508" x)
 | .responsibilitiesOfFiduciary,.taxpayerDuty x => fromRule .taxpayerDuty (resolve (taxpayerDutyRule "18509") x) _ (taxpayerDuty_cases "18509" x)
 | .charitiesOnSchedule,.formContents x => fromRule .formContents (resolve (formContentsRule "18542") x) _ (formContents_cases "18542" x)
 | .lowCostCoverage,.formContents x => fromRule .formContents (resolve (formContentsRule "18543") x) _ (formContents_cases "18543" x)
 | .annualOrganQuestion,.formContents x => fromRule .formContents (resolve (formContentsRule "18544") x) _ (formContents_cases "18544" x)
 | .registryDisclosure,.formContents x => fromRule .formContents (resolve (formContentsRule "19572.5") x) _ (formContents_cases "19572.5" x)
 | .withholdingReturns,.formContents x => fromRule .formContents (resolve (formContentsRule "18551") x) _ (formContents_cases "18551" x)
 | .documentTimes,.lastDay x => fromRule .lastDay (resolve (lastDayRule "US:6071") x) _ (lastDay_cases "US:6071" x)
 | .incomeTimes,.lastDay x => fromRule .lastDay (resolve (lastDayRule "US:6072") x) _ (lastDay_cases "US:6072" x)
 | .transferCutoff,.lastDay x => fromRule .lastDay (resolve (lastDayRule "US:6075") x) _ (lastDay_cases "US:6075" x)
 | .extensionGranted,.lastDay x => fromRule .lastDay (resolve (lastDayRule "US:6081") x) _ (lastDay_cases "US:6081" x)
 | .payAtFiling,.lastDay x => fromRule .lastDay (resolve (lastDayRule "US:6151") x) _ (lastDay_cases "US:6151" x)
 | .firstBusinessDay,.lastDay x => fromRule .lastDay (resolve (lastDayRule "US:7503") x) _ (lastDay_cases "US:7503" x)
 | .californiaYearEnd,.lastDay x => fromRule .lastDay (resolve (lastDayRule "18566") x) _ (lastDay_cases "18566" x)
 | .californiaExtension,.lastDay x => fromRule .lastDay (resolve (lastDayRule "18567") x) _ (lastDay_cases "18567" x)
 | .combatPeriod,.serviceClock x => fromRule .serviceClock (resolve (serviceClockRule "US:7508") x) _ (serviceClock_cases "US:7508" x)
 | .stateAdoptsCombat,.serviceClock x => fromRule .serviceClock (resolve (serviceClockRule "18571") x) _ (serviceClock_cases "18571" x)
 | .stateAbroad,.serviceClock x => fromRule .serviceClock (resolve (serviceClockRule "18570") x) _ (serviceClock_cases "18570" x)
 | .federalDisaster,.disasterTime x => fromRule .disasterTime (resolve (disasterTimeRule "US:7508A") x) _ (disasterTime_cases "US:7508A" x)
 | .stateDisaster,.disasterTime x => fromRule .disasterTime (resolve (disasterTimeRule "18572") x) _ (disasterTime_cases "18572" x)
 | .federalMedium,.filingMedia x => fromRule .filingMedia (resolve (filingMediaRule "US:6011") x) _ (filingMedia_cases "US:6011" x)
 | .stateMedium,.filingMedia x => fromRule .filingMedia (resolve (filingMediaRule "18621.9") x) _ (filingMedia_cases "18621.9" x)
 | .businessMedium,.filingMedia x => fromRule .filingMedia (resolve (filingMediaRule "18621.10") x) _ (filingMedia_cases "18621.10" x)
 | .signingOptions,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "US:6061") x) _ (signatureRules_cases "US:6061" x)
 | .corporateSigner,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "US:6062") x) _ (signatureRules_cases "US:6062" x)
 | .partnershipSigner,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "US:6063") x) _ (signatureRules_cases "US:6063" x)
 | .nameOnDocument,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "US:6064") x) _ (signatureRules_cases "US:6064" x)
 | .verification6065,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "US:6065") x) _ (signatureRules_cases "US:6065" x)
 | .verifiedState,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "18621") x) _ (signatureRules_cases "18621" x)
 | .electronicState,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "18621.5") x) _ (signatureRules_cases "18621.5" x)
 | .compulsoryDisclosure,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "18621.7") x) _ (signatureRules_cases "18621.7" x)
 | .electronicUnderChapter9,.signatureRules x => fromRule .signatureRules (resolve (signatureRulesRule "18626") x) _ (signatureRules_cases "18626" x)
 | .requiredRecords,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "US:6001") x) _ (returnDocuments_cases "US:6001" x)
 | .officerPrepares,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "US:6020") x) _ (returnDocuments_cases "US:6020" x)
 | .requestedPeriod,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "US:6101") x) _ (returnDocuments_cases "US:6101" x)
 | .registrationOfPreparers,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "US:6060") x) _ (returnDocuments_cases "US:6060" x)
 | .preparerRetains,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "US:6107") x) _ (returnDocuments_cases "US:6107" x)
 | .stateRetains,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "18625") x) _ (returnDocuments_cases "18625" x)
 | .federalFractions,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "US:6102") x) _ (returnDocuments_cases "US:6102" x)
 | .stateFractions,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "18623") x) _ (returnDocuments_cases "18623" x)
 | .recordedAssessment,.returnDocuments x => fromRule .returnDocuments (resolve (returnDocumentsRule "US:6203") x) _ (returnDocuments_cases "US:6203" x)
 | .changesToReport,.postAssessment x => fromRule .postAssessment (resolve (postAssessmentRule "18622") x) _ (postAssessment_cases "18622" x)
 | .timelyFederalChange,.postAssessment x => fromRule .postAssessment (resolve (postAssessmentRule "19059") x) _ (postAssessment_cases "19059" x)
 | .lateFederalChange,.postAssessment x => fromRule .postAssessment (resolve (postAssessmentRule "19060") x) _ (postAssessment_cases "19060" x)
 | .refundAfterChange,.postAssessment x => fromRule .postAssessment (resolve (postAssessmentRule "19311") x) _ (postAssessment_cases "19311" x)
 | _,_ => pending
def library : ByText.Group Code Question Reply := ⟨Code.words,findRule⟩
abbrev Given := ByText.Input Code Question
abbrev program := library.program
abbrev Enrolled := library.Entry
abbrev Disposition := SourceReading.Decision Reply
abbrev consequence := library.apply
theorem on_text {p : Paragraphs.Page} (c : Enrolled p) (g : Option Bool) (q : Question) (v : Reply) :
    consequence ⟨c.rule,g,q⟩ = .effect v ↔
      g = some true ∧ p.body.map Prod.snd = c.rule.words ∧ (findRule c.rule q).permits v :=
  ByText.full_reading library c g q v

def ask (code : Code) (x : Question) : Given := ⟨code,some true,x⟩


private theorem sameJointDuty (q : WageJoint) :
    jointDutyRule "US:6012" q = jointDutyRule "18501" q := by
  simp only [jointDutyRule, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]

private theorem sameIntake (a b : Code) (ctx : Option Bool) (q : Question)
    (h : (findRule a q).result=(findRule b q).result) :
    consequence ⟨a,ctx,q⟩ = consequence ⟨b,ctx,q⟩ := by
  simp only [consequence, ByText.Group.apply, LiteralLaw.attach, ByText.Group.program, library, h]

set_option maxRecDepth 12000
theorem wageBill_identical (ctx : Option Bool) (q : WageJoint) :
   consequence ⟨.reportIncome,ctx,.wageObligation q⟩ = consequence ⟨.stateIncomeReport,ctx,.wageObligation q⟩ :=
   sameIntake .reportIncome .stateIncomeReport ctx (.wageObligation q) (by
     change (resolve (jointDutyRule "US:6012") q).map Reply.wageObligation =
            (resolve (jointDutyRule "18501") q).map Reply.wageObligation
     rw [show jointDutyRule "US:6012" = jointDutyRule "18501" from funext sameJointDuty])
end TaxLaw.CodeConstructionLaw

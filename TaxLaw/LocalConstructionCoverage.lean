import TaxLaw.CodeConstructionRules
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open LocalCases (LocalRule allBound)

inductive ConstructionFocus where
  | actTitle | existingProvision | officeAtCommencement | pendingProceeding | generalProvisions
  | codeHeadings | deputyMayAct | incorporatedLaw | informality | ordinaryMail
  | unseveredRemainder | codeCommencement | chooseCounty | sisterState | sueAcrossStates
  | certifiedMail | writtenRecord | sectionReference | tenseScope | genderScope
  | stateSpouse | numberScope | cityScope | countyScope | modalVerb
  | affirmedOath | signedMark | civilPerson | stateController | localAuditor
  | propertyAssessee | partnershipScope | resolvingConflict | underOldTitle | federalDepositary
  | landRedemption | medicalMaterial | mistakenPayment | specialPopulation | internetAndNewspaper
  | readjustedCharge | agencyRole | transferredJob | boardPrecedent | newExpenditure
  | consolidateAdministration | originalFilm840 | originalFilm841 | filmAndDiversity | historicCredits
  | replacementReturns | oldElection | deceasedAmendment | stateElectionBars | refundCodeDate
  | assessmentCodeDate | actualJointDate | largerJointBill | formerSeparate | federalFamily
  | stateFamily | commonYearEnd | commonLiability | innocentFederal | innocentState
  | partnerGroup | directorGroup | serviceGroup | stateIdNumber | reportIncome
  | omitComputedTax | reportSelfEmployment | executorReports | annualGifts | stateIncomeReport
  | reportForPrincipal | reportDecedent | reportIncapacity | exemptTrustReturn | severalFiduciaries
  | responsibilitiesOfFiduciary | charitiesOnSchedule | lowCostCoverage | annualOrganQuestion | registryDisclosure
  | withholdingReturns | documentTimes | incomeTimes | transferCutoff | extensionGranted
  | payAtFiling | firstBusinessDay | californiaYearEnd | californiaExtension | combatPeriod
  | stateAdoptsCombat | stateAbroad | federalDisaster | stateDisaster | federalMedium
  | stateMedium | businessMedium | signingOptions | corporateSigner | partnershipSigner
  | nameOnDocument | verification6065 | verifiedState | electronicState | compulsoryDisclosure
  | electronicUnderChapter9 | requiredRecords | officerPrepares | requestedPeriod | registrationOfPreparers
  | preparerRetains | stateRetains | federalFractions | stateFractions | recordedAssessment
  | changesToReport | timelyFederalChange | lateFederalChange | refundAfterChange
  deriving DecidableEq

def checkedItems : List ConstructionFocus :=
  [.actTitle,.existingProvision,.officeAtCommencement,.pendingProceeding,.generalProvisions,
   .codeHeadings,.deputyMayAct,.incorporatedLaw,.informality,.ordinaryMail,
   .unseveredRemainder,.codeCommencement,.chooseCounty,.sisterState,.sueAcrossStates,
   .certifiedMail,.writtenRecord,.sectionReference,.tenseScope,.genderScope,
   .stateSpouse,.numberScope,.cityScope,.countyScope,.modalVerb,
   .affirmedOath,.signedMark,.civilPerson,.stateController,.localAuditor,
   .propertyAssessee,.partnershipScope,.resolvingConflict,.underOldTitle,.federalDepositary,
   .landRedemption,.medicalMaterial,.mistakenPayment,.specialPopulation,.internetAndNewspaper,
   .readjustedCharge,.agencyRole,.transferredJob,.boardPrecedent,.newExpenditure,
   .consolidateAdministration,.originalFilm840,.originalFilm841,.filmAndDiversity,.historicCredits,
   .replacementReturns,.oldElection,.deceasedAmendment,.stateElectionBars,.refundCodeDate,
   .assessmentCodeDate,.actualJointDate,.largerJointBill,.formerSeparate,.federalFamily,
   .stateFamily,.commonYearEnd,.commonLiability,.innocentFederal,.innocentState,
   .partnerGroup,.directorGroup,.serviceGroup,.stateIdNumber,.reportIncome,
   .omitComputedTax,.reportSelfEmployment,.executorReports,.annualGifts,.stateIncomeReport,
   .reportForPrincipal,.reportDecedent,.reportIncapacity,.exemptTrustReturn,.severalFiduciaries,
   .responsibilitiesOfFiduciary,.charitiesOnSchedule,.lowCostCoverage,.annualOrganQuestion,.registryDisclosure,
   .withholdingReturns,.documentTimes,.incomeTimes,.transferCutoff,.extensionGranted,
   .payAtFiling,.firstBusinessDay,.californiaYearEnd,.californiaExtension,.combatPeriod,
   .stateAdoptsCombat,.stateAbroad,.federalDisaster,.stateDisaster,.federalMedium,
   .stateMedium,.businessMedium,.signingOptions,.corporateSigner,.partnershipSigner,
   .nameOnDocument,.verification6065,.verifiedState,.electronicState,.compulsoryDisclosure,
   .electronicUnderChapter9,.requiredRecords,.officerPrepares,.requestedPeriod,.registrationOfPreparers,
   .preparerRetains,.stateRetains,.federalFractions,.stateFractions,.recordedAssessment,
   .changesToReport,.timelyFederalChange,.lateFederalChange,.refundAfterChange]

def sectionPlan : ConstructionFocus → LocalRule library
  | .actTitle =>
     ⟨"CA:1@RTC1.1939154",.actTitle,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "1"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "1") x)⟩
  | .existingProvision =>
     ⟨"CA:2@RTC2.1939154",.existingProvision,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "2"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "2") x)⟩
  | .officeAtCommencement =>
     ⟨"CA:3@RTC3.1939154",.officeAtCommencement,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "3"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "3") x)⟩
  | .pendingProceeding =>
     ⟨"CA:4@RTC4.1939154",.pendingProceeding,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "4"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "4") x)⟩
  | .generalProvisions =>
     ⟨"CA:5@RTC5.1939154",.generalProvisions,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "5"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "5") x)⟩
  | .codeHeadings =>
     ⟨"CA:6@RTC6.1939154",.codeHeadings,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "6"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "6") x)⟩
  | .deputyMayAct =>
     ⟨"CA:7@RTC7.1943874",.deputyMayAct,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "7"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "7") x)⟩
  | .incorporatedLaw =>
     ⟨"CA:9@RTC9.1939154",.incorporatedLaw,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "9"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "9") x)⟩
  | .informality =>
     ⟨"CA:24@RTC24.1939154",.informality,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "24"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "24") x)⟩
  | .ordinaryMail =>
     ⟨"CA:25@RTC25.1939154",.ordinaryMail,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "25"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "25") x)⟩
  | .unseveredRemainder =>
     ⟨"CA:26@RTC26.1939154",.unseveredRemainder,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "26"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "26") x)⟩
  | .codeCommencement =>
     ⟨"CA:27@RTC27.1939154",.codeCommencement,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "27"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "27") x)⟩
  | .chooseCounty =>
     ⟨"CA:29@RTC29.1951655",.chooseCounty,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "29"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "29") x)⟩
  | .sisterState =>
     ⟨"CA:30@RTC30.19511381",.sisterState,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "30"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "30") x)⟩
  | .sueAcrossStates =>
     ⟨"CA:31@RTC31.1953569",.sueAcrossStates,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "31"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "31") x)⟩
  | .certifiedMail =>
     ⟨"CA:36@RTC36.1970287",.certifiedMail,_,_,Question.continuity,Reply.continuity,
       casesFor (continuityRule "36"),fun x => congrArg (Option.map Reply.continuity) (resolve_by_cases (continuityRule "36") x)⟩
  | .writtenRecord =>
     ⟨"CA:8@RTC8.1939154",.writtenRecord,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "8"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "8") x)⟩
  | .sectionReference =>
     ⟨"CA:10@RTC10.1939154",.sectionReference,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "10"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "10") x)⟩
  | .tenseScope =>
     ⟨"CA:11@RTC11.1939154",.tenseScope,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "11"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "11") x)⟩
  | .genderScope =>
     ⟨"CA:12@RTC12.1939154",.genderScope,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "12"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "12") x)⟩
  | .stateSpouse =>
     ⟨"CA:12.2@RTC12.2.20165094",.stateSpouse,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "12.2"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "12.2") x)⟩
  | .numberScope =>
     ⟨"CA:13@RTC13.1939154",.numberScope,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "13"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "13") x)⟩
  | .cityScope =>
     ⟨"CA:14@RTC14.1939154",.cityScope,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "14"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "14") x)⟩
  | .countyScope =>
     ⟨"CA:15@RTC15.1939154",.countyScope,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "15"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "15") x)⟩
  | .modalVerb =>
     ⟨"CA:16@RTC16.1939154",.modalVerb,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "16"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "16") x)⟩
  | .affirmedOath =>
     ⟨"CA:17@RTC17.1957323",.affirmedOath,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "17"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "17") x)⟩
  | .signedMark =>
     ⟨"CA:18@RTC18.1939154",.signedMark,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "18"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "18") x)⟩
  | .civilPerson =>
     ⟨"CA:19@RTC19.199567910",.civilPerson,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "19"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "19") x)⟩
  | .stateController =>
     ⟨"CA:21@RTC21.1939154",.stateController,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "21"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "21") x)⟩
  | .localAuditor =>
     ⟨"CA:22@RTC22.1939154",.localAuditor,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "22"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "22") x)⟩
  | .propertyAssessee =>
     ⟨"CA:23@RTC23.1939154",.propertyAssessee,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "23"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "23") x)⟩
  | .partnershipScope =>
     ⟨"CA:28.5@RTC28.5.199567911",.partnershipScope,_,_,Question.wordSense,Reply.wordSense,
       casesFor (wordSenseRule "28.5"),fun x => congrArg (Option.map Reply.wordSense) (resolve_by_cases (wordSenseRule "28.5") x)⟩
  | .resolvingConflict =>
     ⟨"US:7852",.resolvingConflict,_,_,Question.titleTransition,Reply.titleTransition,
       casesFor (titleTransitionRule "US:7852"),fun x => congrArg (Option.map Reply.titleTransition) (resolve_by_cases (titleTransitionRule "US:7852") x)⟩
  | .underOldTitle =>
     ⟨"US:7807",.underOldTitle,_,_,Question.titleTransition,Reply.titleTransition,
       casesFor (titleTransitionRule "US:7807"),fun x => congrArg (Option.map Reply.titleTransition) (resolve_by_cases (titleTransitionRule "US:7807") x)⟩
  | .federalDepositary =>
     ⟨"US:7808",.federalDepositary,_,_,Question.titleTransition,Reply.titleTransition,
       casesFor (titleTransitionRule "US:7808"),fun x => congrArg (Option.map Reply.titleTransition) (resolve_by_cases (titleTransitionRule "US:7808") x)⟩
  | .landRedemption =>
     ⟨"US:7810",.landRedemption,_,_,Question.titleTransition,Reply.titleTransition,
       casesFor (titleTransitionRule "US:7810"),fun x => congrArg (Option.map Reply.titleTransition) (resolve_by_cases (titleTransitionRule "US:7810") x)⟩
  | .medicalMaterial =>
     ⟨"CA:33@RTC33.1965930",.medicalMaterial,_,_,Question.localProcedure,Reply.localProcedure,
       casesFor (localProcedureRule "33"),fun x => congrArg (Option.map Reply.localProcedure) (resolve_by_cases (localProcedureRule "33") x)⟩
  | .mistakenPayment =>
     ⟨"CA:34@RTC34.19692",.mistakenPayment,_,_,Question.localProcedure,Reply.localProcedure,
       casesFor (localProcedureRule "34"),fun x => congrArg (Option.map Reply.localProcedure) (resolve_by_cases (localProcedureRule "34") x)⟩
  | .specialPopulation =>
     ⟨"CA:35@RTC35.19874401",.specialPopulation,_,_,Question.localProcedure,Reply.localProcedure,
       casesFor (localProcedureRule "35"),fun x => congrArg (Option.map Reply.localProcedure) (resolve_by_cases (localProcedureRule "35") x)⟩
  | .internetAndNewspaper =>
     ⟨"CA:36.5@RTC36.5.20173361",.internetAndNewspaper,_,_,Question.localProcedure,Reply.localProcedure,
       casesFor (localProcedureRule "36.5"),fun x => congrArg (Option.map Reply.localProcedure) (resolve_by_cases (localProcedureRule "36.5") x)⟩
  | .readjustedCharge =>
     ⟨"CA:37@RTC37.19812423",.readjustedCharge,_,_,Question.localProcedure,Reply.localProcedure,
       casesFor (localProcedureRule "37"),fun x => congrArg (Option.map Reply.localProcedure) (resolve_by_cases (localProcedureRule "37") x)⟩
  | .agencyRole =>
     ⟨"CA:20@RTC20.20171615",.agencyRole,_,_,Question.boardPlan,Reply.boardPlan,
       casesFor (boardPlanRule "20"),fun x => congrArg (Option.map Reply.boardPlan) (resolve_by_cases (boardPlanRule "20") x)⟩
  | .transferredJob =>
     ⟨"CA:20.5@RTC20.5.201725216",.transferredJob,_,_,Question.boardPlan,Reply.boardPlan,
       casesFor (boardPlanRule "20.5"),fun x => congrArg (Option.map Reply.boardPlan) (resolve_by_cases (boardPlanRule "20.5") x)⟩
  | .boardPrecedent =>
     ⟨"CA:40@RTC40.20127881",.boardPrecedent,_,_,Question.boardPlan,Reply.boardPlan,
       casesFor (boardPlanRule "40"),fun x => congrArg (Option.map Reply.boardPlan) (resolve_by_cases (boardPlanRule "40") x)⟩
  | .newExpenditure =>
     ⟨"CA:41@RTC41.20241241",.newExpenditure,_,_,Question.boardPlan,Reply.boardPlan,
       casesFor (boardPlanRule "41"),fun x => congrArg (Option.map Reply.boardPlan) (resolve_by_cases (boardPlanRule "41") x)⟩
  | .consolidateAdministration =>
     ⟨"CA:38@RTC38.20035691",.consolidateAdministration,_,_,Question.mandatedStudies,Reply.mandatedStudies,
       casesFor (mandatedStudiesRule "38"),fun x => congrArg (Option.map Reply.mandatedStudies) (resolve_by_cases (mandatedStudiesRule "38") x)⟩
  | .originalFilm840 =>
     ⟨"CA:38.7@RTC38.7.20128401",.originalFilm840,_,_,Question.mandatedStudies,Reply.mandatedStudies,
       casesFor (mandatedStudiesRule "38.7"),fun x => congrArg (Option.map Reply.mandatedStudies) (resolve_by_cases (mandatedStudiesRule "38.7") x)⟩
  | .originalFilm841 =>
     ⟨"CA:38.7@RTC38.7.20128411",.originalFilm841,_,_,Question.mandatedStudies,Reply.mandatedStudies,
       casesFor (mandatedStudiesRule "38.7"),fun x => congrArg (Option.map Reply.mandatedStudies) (resolve_by_cases (mandatedStudiesRule "38.7") x)⟩
  | .filmAndDiversity =>
     ⟨"CA:38.9@RTC38.9.20211141",.filmAndDiversity,_,_,Question.mandatedStudies,Reply.mandatedStudies,
       casesFor (mandatedStudiesRule "38.9"),fun x => congrArg (Option.map Reply.mandatedStudies) (resolve_by_cases (mandatedStudiesRule "38.9") x)⟩
  | .historicCredits =>
     ⟨"CA:38.10@RTC38.10.2021821",.historicCredits,_,_,Question.mandatedStudies,Reply.mandatedStudies,
       casesFor (mandatedStudiesRule "38.10"),fun x => congrArg (Option.map Reply.mandatedStudies) (resolve_by_cases (mandatedStudiesRule "38.10") x)⟩
  | .replacementReturns =>
     ⟨"CA:18522@RTC18522.201650103",.replacementReturns,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18522"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18522") x)⟩
  | .oldElection =>
     ⟨"CA:18523@RTC18523.19933126",.oldElection,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18523"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18523") x)⟩
  | .deceasedAmendment =>
     ⟨"CA:18524@RTC18524.19933126",.deceasedAmendment,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18524"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18524") x)⟩
  | .stateElectionBars =>
     ⟨"CA:18526@RTC18526.19933126",.stateElectionBars,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18526"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18526") x)⟩
  | .refundCodeDate =>
     ⟨"CA:18527@RTC18527.19933126",.refundCodeDate,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18527"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18527") x)⟩
  | .assessmentCodeDate =>
     ⟨"CA:18528@RTC18528.20008637",.assessmentCodeDate,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18528"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18528") x)⟩
  | .actualJointDate =>
     ⟨"CA:18529@RTC18529.19933126",.actualJointDate,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18529"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18529") x)⟩
  | .largerJointBill =>
     ⟨"CA:18530@RTC18530.201650104",.largerJointBill,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18530"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18530") x)⟩
  | .formerSeparate =>
     ⟨"CA:18531@RTC18531.19933126",.formerSeparate,_,_,Question.amendedState,Reply.amendedState,
       casesFor (amendedStateRule "18531"),fun x => congrArg (Option.map Reply.amendedState) (resolve_by_cases (amendedStateRule "18531") x)⟩
  | .federalFamily =>
     ⟨"US:6013",.federalFamily,_,_,Question.filingProfile,Reply.filingProfile,
       casesFor (filingProfileRule "US:6013"),fun x => congrArg (Option.map Reply.filingProfile) (resolve_by_cases (filingProfileRule "US:6013") x)⟩
  | .stateFamily =>
     ⟨"CA:18521@RTC18521.20068024",.stateFamily,_,_,Question.filingProfile,Reply.filingProfile,
       casesFor (filingProfileRule "18521"),fun x => congrArg (Option.map Reply.filingProfile) (resolve_by_cases (filingProfileRule "18521") x)⟩
  | .commonYearEnd =>
     ⟨"CA:18531.5@RTC18531.5.201650105",.commonYearEnd,_,_,Question.filingProfile,Reply.filingProfile,
       casesFor (filingProfileRule "18531.5"),fun x => congrArg (Option.map Reply.filingProfile) (resolve_by_cases (filingProfileRule "18531.5") x)⟩
  | .commonLiability =>
     ⟨"CA:18532@RTC18532.201650106",.commonLiability,_,_,Question.filingProfile,Reply.filingProfile,
       casesFor (filingProfileRule "18532"),fun x => congrArg (Option.map Reply.filingProfile) (resolve_by_cases (filingProfileRule "18532") x)⟩
  | .innocentFederal =>
     ⟨"US:6015",.innocentFederal,_,_,Question.spousalReview,Reply.spousalReview,
       casesFor (spousalReviewRule "US:6015"),fun x => congrArg (Option.map Reply.spousalReview) (resolve_by_cases (spousalReviewRule "US:6015") x)⟩
  | .innocentState =>
     ⟨"CA:18533@RTC18533.20103181",.innocentState,_,_,Question.spousalReview,Reply.spousalReview,
       casesFor (spousalReviewRule "18533"),fun x => congrArg (Option.map Reply.spousalReview) (resolve_by_cases (spousalReviewRule "18533") x)⟩
  | .partnerGroup =>
     ⟨"CA:18535@RTC18535.200875165",.partnerGroup,_,_,Question.groupReview,Reply.groupReview,
       casesFor (groupReviewRule "18535"),fun x => congrArg (Option.map Reply.groupReview) (resolve_by_cases (groupReviewRule "18535") x)⟩
  | .directorGroup =>
     ⟨"CA:18536@RTC18536.200875166",.directorGroup,_,_,Question.groupReview,Reply.groupReview,
       casesFor (groupReviewRule "18536"),fun x => congrArg (Option.map Reply.groupReview) (resolve_by_cases (groupReviewRule "18536") x)⟩
  | .serviceGroup =>
     ⟨"CA:18537@RTC18537.2025732",.serviceGroup,_,_,Question.groupReview,Reply.groupReview,
       casesFor (groupReviewRule "18537"),fun x => congrArg (Option.map Reply.groupReview) (resolve_by_cases (groupReviewRule "18537") x)⟩
  | .stateIdNumber =>
     ⟨"CA:18624@RTC18624.202623630",.stateIdNumber,_,_,Question.groupReview,Reply.groupReview,
       casesFor (groupReviewRule "18624"),fun x => congrArg (Option.map Reply.groupReview) (resolve_by_cases (groupReviewRule "18624") x)⟩
  | .reportIncome =>
     ⟨"US:6012",.reportIncome,_,_,Question.dutyReview,Reply.dutyReview,
       casesFor (dutyReviewRule "US:6012"),fun x => congrArg (Option.map Reply.dutyReview) (resolve_by_cases (dutyReviewRule "US:6012") x)⟩
  | .omitComputedTax =>
     ⟨"US:6014",.omitComputedTax,_,_,Question.dutyReview,Reply.dutyReview,
       casesFor (dutyReviewRule "US:6014"),fun x => congrArg (Option.map Reply.dutyReview) (resolve_by_cases (dutyReviewRule "US:6014") x)⟩
  | .reportSelfEmployment =>
     ⟨"US:6017",.reportSelfEmployment,_,_,Question.dutyReview,Reply.dutyReview,
       casesFor (dutyReviewRule "US:6017"),fun x => congrArg (Option.map Reply.dutyReview) (resolve_by_cases (dutyReviewRule "US:6017") x)⟩
  | .executorReports =>
     ⟨"US:6018",.executorReports,_,_,Question.dutyReview,Reply.dutyReview,
       casesFor (dutyReviewRule "US:6018"),fun x => congrArg (Option.map Reply.dutyReview) (resolve_by_cases (dutyReviewRule "US:6018") x)⟩
  | .annualGifts =>
     ⟨"US:6019",.annualGifts,_,_,Question.dutyReview,Reply.dutyReview,
       casesFor (dutyReviewRule "US:6019"),fun x => congrArg (Option.map Reply.dutyReview) (resolve_by_cases (dutyReviewRule "US:6019") x)⟩
  | .stateIncomeReport =>
     ⟨"CA:18501@RTC18501.201650102",.stateIncomeReport,_,_,Question.taxpayerDuty,Reply.taxpayerDuty,
       casesFor (taxpayerDutyRule "18501"),fun x => congrArg (Option.map Reply.taxpayerDuty) (resolve_by_cases (taxpayerDutyRule "18501") x)⟩
  | .reportForPrincipal =>
     ⟨"CA:18505@RTC18505.20008633",.reportForPrincipal,_,_,Question.taxpayerDuty,Reply.taxpayerDuty,
       casesFor (taxpayerDutyRule "18505"),fun x => congrArg (Option.map Reply.taxpayerDuty) (resolve_by_cases (taxpayerDutyRule "18505") x)⟩
  | .reportDecedent =>
     ⟨"CA:18505.3@RTC18505.3.20008634",.reportDecedent,_,_,Question.taxpayerDuty,Reply.taxpayerDuty,
       casesFor (taxpayerDutyRule "18505.3"),fun x => congrArg (Option.map Reply.taxpayerDuty) (resolve_by_cases (taxpayerDutyRule "18505.3") x)⟩
  | .reportIncapacity =>
     ⟨"CA:18505.6@RTC18505.6.20008631",.reportIncapacity,_,_,Question.taxpayerDuty,Reply.taxpayerDuty,
       casesFor (taxpayerDutyRule "18505.6"),fun x => congrArg (Option.map Reply.taxpayerDuty) (resolve_by_cases (taxpayerDutyRule "18505.6") x)⟩
  | .exemptTrustReturn =>
     ⟨"CA:18506@RTC18506.19933126",.exemptTrustReturn,_,_,Question.taxpayerDuty,Reply.taxpayerDuty,
       casesFor (taxpayerDutyRule "18506"),fun x => congrArg (Option.map Reply.taxpayerDuty) (resolve_by_cases (taxpayerDutyRule "18506") x)⟩
  | .severalFiduciaries =>
     ⟨"CA:18508@RTC18508.20008636",.severalFiduciaries,_,_,Question.taxpayerDuty,Reply.taxpayerDuty,
       casesFor (taxpayerDutyRule "18508"),fun x => congrArg (Option.map Reply.taxpayerDuty) (resolve_by_cases (taxpayerDutyRule "18508") x)⟩
  | .responsibilitiesOfFiduciary =>
     ⟨"CA:18509@RTC18509.19933126",.responsibilitiesOfFiduciary,_,_,Question.taxpayerDuty,Reply.taxpayerDuty,
       casesFor (taxpayerDutyRule "18509"),fun x => congrArg (Option.map Reply.taxpayerDuty) (resolve_by_cases (taxpayerDutyRule "18509") x)⟩
  | .charitiesOnSchedule =>
     ⟨"CA:18542@RTC18542.19933126",.charitiesOnSchedule,_,_,Question.formContents,Reply.formContents,
       casesFor (formContentsRule "18542"),fun x => congrArg (Option.map Reply.formContents) (resolve_by_cases (formContentsRule "18542") x)⟩
  | .lowCostCoverage =>
     ⟨"CA:18543@RTC18543.20221702",.lowCostCoverage,_,_,Question.formContents,Reply.formContents,
       casesFor (formContentsRule "18543"),fun x => congrArg (Option.map Reply.formContents) (resolve_by_cases (formContentsRule "18543") x)⟩
  | .annualOrganQuestion =>
     ⟨"CA:18544@RTC18544.20235731",.annualOrganQuestion,_,_,Question.formContents,Reply.formContents,
       casesFor (formContentsRule "18544"),fun x => congrArg (Option.map Reply.formContents) (resolve_by_cases (formContentsRule "18544") x)⟩
  | .registryDisclosure =>
     ⟨"CA:19572.5@RTC19572.5.20235732",.registryDisclosure,_,_,Question.formContents,Reply.formContents,
       casesFor (formContentsRule "19572.5"),fun x => congrArg (Option.map Reply.formContents) (resolve_by_cases (formContentsRule "19572.5") x)⟩
  | .withholdingReturns =>
     ⟨"CA:18551@RTC18551.19933126",.withholdingReturns,_,_,Question.formContents,Reply.formContents,
       casesFor (formContentsRule "18551"),fun x => congrArg (Option.map Reply.formContents) (resolve_by_cases (formContentsRule "18551") x)⟩
  | .documentTimes =>
     ⟨"US:6071",.documentTimes,_,_,Question.lastDay,Reply.lastDay,
       casesFor (lastDayRule "US:6071"),fun x => congrArg (Option.map Reply.lastDay) (resolve_by_cases (lastDayRule "US:6071") x)⟩
  | .incomeTimes =>
     ⟨"US:6072",.incomeTimes,_,_,Question.lastDay,Reply.lastDay,
       casesFor (lastDayRule "US:6072"),fun x => congrArg (Option.map Reply.lastDay) (resolve_by_cases (lastDayRule "US:6072") x)⟩
  | .transferCutoff =>
     ⟨"US:6075",.transferCutoff,_,_,Question.lastDay,Reply.lastDay,
       casesFor (lastDayRule "US:6075"),fun x => congrArg (Option.map Reply.lastDay) (resolve_by_cases (lastDayRule "US:6075") x)⟩
  | .extensionGranted =>
     ⟨"US:6081",.extensionGranted,_,_,Question.lastDay,Reply.lastDay,
       casesFor (lastDayRule "US:6081"),fun x => congrArg (Option.map Reply.lastDay) (resolve_by_cases (lastDayRule "US:6081") x)⟩
  | .payAtFiling =>
     ⟨"US:6151",.payAtFiling,_,_,Question.lastDay,Reply.lastDay,
       casesFor (lastDayRule "US:6151"),fun x => congrArg (Option.map Reply.lastDay) (resolve_by_cases (lastDayRule "US:6151") x)⟩
  | .firstBusinessDay =>
     ⟨"US:7503",.firstBusinessDay,_,_,Question.lastDay,Reply.lastDay,
       casesFor (lastDayRule "US:7503"),fun x => congrArg (Option.map Reply.lastDay) (resolve_by_cases (lastDayRule "US:7503") x)⟩
  | .californiaYearEnd =>
     ⟨"CA:18566@RTC18566.19933126",.californiaYearEnd,_,_,Question.lastDay,Reply.lastDay,
       casesFor (lastDayRule "18566"),fun x => congrArg (Option.map Reply.lastDay) (resolve_by_cases (lastDayRule "18566") x)⟩
  | .californiaExtension =>
     ⟨"CA:18567@RTC18567.20172113",.californiaExtension,_,_,Question.lastDay,Reply.lastDay,
       casesFor (lastDayRule "18567"),fun x => congrArg (Option.map Reply.lastDay) (resolve_by_cases (lastDayRule "18567") x)⟩
  | .combatPeriod =>
     ⟨"US:7508",.combatPeriod,_,_,Question.serviceClock,Reply.serviceClock,
       casesFor (serviceClockRule "US:7508"),fun x => congrArg (Option.map Reply.serviceClock) (resolve_by_cases (serviceClockRule "US:7508") x)⟩
  | .stateAdoptsCombat =>
     ⟨"CA:18571@RTC18571.200569141",.stateAdoptsCombat,_,_,Question.serviceClock,Reply.serviceClock,
       casesFor (serviceClockRule "18571"),fun x => congrArg (Option.map Reply.serviceClock) (resolve_by_cases (serviceClockRule "18571") x)⟩
  | .stateAbroad =>
     ⟨"CA:18570@RTC18570.19933126",.stateAbroad,_,_,Question.serviceClock,Reply.serviceClock,
       casesFor (serviceClockRule "18570"),fun x => congrArg (Option.map Reply.serviceClock) (resolve_by_cases (serviceClockRule "18570") x)⟩
  | .federalDisaster =>
     ⟨"US:7508A",.federalDisaster,_,_,Question.disasterTime,Reply.disasterTime,
       casesFor (disasterTimeRule "US:7508A"),fun x => congrArg (Option.map Reply.disasterTime) (resolve_by_cases (disasterTimeRule "US:7508A") x)⟩
  | .stateDisaster =>
     ⟨"CA:18572@RTC18572.20243428",.stateDisaster,_,_,Question.disasterTime,Reply.disasterTime,
       casesFor (disasterTimeRule "18572"),fun x => congrArg (Option.map Reply.disasterTime) (resolve_by_cases (disasterTimeRule "18572") x)⟩
  | .federalMedium =>
     ⟨"US:6011",.federalMedium,_,_,Question.filingMedia,Reply.filingMedia,
       casesFor (filingMediaRule "US:6011"),fun x => congrArg (Option.map Reply.filingMedia) (resolve_by_cases (filingMediaRule "US:6011") x)⟩
  | .stateMedium =>
     ⟨"CA:18621.9@RTC18621.9.20034551",.stateMedium,_,_,Question.filingMedia,Reply.filingMedia,
       casesFor (filingMediaRule "18621.9"),fun x => congrArg (Option.map Reply.filingMedia) (resolve_by_cases (filingMediaRule "18621.9") x)⟩
  | .businessMedium =>
     ⟨"CA:18621.10@RTC18621.10.20144785",.businessMedium,_,_,Question.filingMedia,Reply.filingMedia,
       casesFor (filingMediaRule "18621.10"),fun x => congrArg (Option.map Reply.filingMedia) (resolve_by_cases (filingMediaRule "18621.10") x)⟩
  | .signingOptions =>
     ⟨"US:6061",.signingOptions,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "US:6061"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "US:6061") x)⟩
  | .corporateSigner =>
     ⟨"US:6062",.corporateSigner,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "US:6062"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "US:6062") x)⟩
  | .partnershipSigner =>
     ⟨"US:6063",.partnershipSigner,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "US:6063"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "US:6063") x)⟩
  | .nameOnDocument =>
     ⟨"US:6064",.nameOnDocument,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "US:6064"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "US:6064") x)⟩
  | .verification6065 =>
     ⟨"US:6065",.verification6065,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "US:6065"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "US:6065") x)⟩
  | .verifiedState =>
     ⟨"CA:18621@RTC18621.1994124341",.verifiedState,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "18621"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "18621") x)⟩
  | .electronicState =>
     ⟨"CA:18621.5@RTC18621.5.199760510",.electronicState,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "18621.5"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "18621.5") x)⟩
  | .compulsoryDisclosure =>
     ⟨"CA:18621.7@RTC18621.7.200010846",.compulsoryDisclosure,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "18621.7"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "18621.7") x)⟩
  | .electronicUnderChapter9 =>
     ⟨"CA:18626@RTC18626.19958451",.electronicUnderChapter9,_,_,Question.signatureRules,Reply.signatureRules,
       casesFor (signatureRulesRule "18626"),fun x => congrArg (Option.map Reply.signatureRules) (resolve_by_cases (signatureRulesRule "18626") x)⟩
  | .requiredRecords =>
     ⟨"US:6001",.requiredRecords,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "US:6001"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "US:6001") x)⟩
  | .officerPrepares =>
     ⟨"US:6020",.officerPrepares,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "US:6020"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "US:6020") x)⟩
  | .requestedPeriod =>
     ⟨"US:6101",.requestedPeriod,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "US:6101"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "US:6101") x)⟩
  | .registrationOfPreparers =>
     ⟨"US:6060",.registrationOfPreparers,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "US:6060"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "US:6060") x)⟩
  | .preparerRetains =>
     ⟨"US:6107",.preparerRetains,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "US:6107"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "US:6107") x)⟩
  | .stateRetains =>
     ⟨"CA:18625@RTC18625.19933126",.stateRetains,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "18625"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "18625") x)⟩
  | .federalFractions =>
     ⟨"US:6102",.federalFractions,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "US:6102"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "US:6102") x)⟩
  | .stateFractions =>
     ⟨"CA:18623@RTC18623.19933126",.stateFractions,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "18623"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "18623") x)⟩
  | .recordedAssessment =>
     ⟨"US:6203",.recordedAssessment,_,_,Question.returnDocuments,Reply.returnDocuments,
       casesFor (returnDocumentsRule "US:6203"),fun x => congrArg (Option.map Reply.returnDocuments) (resolve_by_cases (returnDocumentsRule "US:6203") x)⟩
  | .changesToReport =>
     ⟨"CA:18622@RTC18622.199998756",.changesToReport,_,_,Question.postAssessment,Reply.postAssessment,
       casesFor (postAssessmentRule "18622"),fun x => congrArg (Option.map Reply.postAssessment) (resolve_by_cases (postAssessmentRule "18622") x)⟩
  | .timelyFederalChange =>
     ⟨"CA:19059@RTC19059.199998771",.timelyFederalChange,_,_,Question.postAssessment,Reply.postAssessment,
       casesFor (postAssessmentRule "19059"),fun x => congrArg (Option.map Reply.postAssessment) (resolve_by_cases (postAssessmentRule "19059") x)⟩
  | .lateFederalChange =>
     ⟨"CA:19060@RTC19060.199998772",.lateFederalChange,_,_,Question.postAssessment,Reply.postAssessment,
       casesFor (postAssessmentRule "19060"),fun x => congrArg (Option.map Reply.postAssessment) (resolve_by_cases (postAssessmentRule "19060") x)⟩
  | .refundAfterChange =>
     ⟨"CA:19311@RTC19311.202623632",.refundAfterChange,_,_,Question.postAssessment,Reply.postAssessment,
       casesFor (postAssessmentRule "19311"),fun x => congrArg (Option.map Reply.postAssessment) (resolve_by_cases (postAssessmentRule "19311") x)⟩

variable (sources : ConstructionFocus → Paragraphs.Page)
def sourceKeys := LocalCases.keys sources checkedItems
def localCertificates (src : allBound sectionPlan sources) :=
     checkedItems.map (LocalCases.certify sectionPlan sources src)
theorem local_sections_complete (src : allBound sectionPlan sources) :
     Whole.complete (sourceKeys sources) (localCertificates sources src) 2025 :=
    LocalCases.table_complete _ _ _ src (by intro h; cases h)

def continuityCode : Preliminary → Code
 | .actTitle => .actTitle
 | .existingProvision .. => .existingProvision
 | .officeAtCommencement .. => .officeAtCommencement
 | .pendingProceeding .. => .pendingProceeding
 | .generalProvisions .. => .generalProvisions
 | .codeHeadings .. => .codeHeadings
 | .deputyMayAct .. => .deputyMayAct
 | .incorporatedLaw .. => .incorporatedLaw
 | .informality .. => .informality
 | .ordinaryMail .. => .ordinaryMail
 | .unseveredRemainder .. => .unseveredRemainder
 | .codeCommencement .. => .codeCommencement
 | .chooseCounty .. => .chooseCounty
 | .sisterState .. => .sisterState
 | .sueAcrossStates .. => .sueAcrossStates
 | .certifiedMail .. => .certifiedMail

theorem continuity_every_paragraph (x : Preliminary) :
    coveredRows (preliminary x) (continuityCode x).words ∧
    consequence ⟨continuityCode x,some true,.continuity x⟩ = .effect (.continuity (decidePlan (preliminary x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def wordSenseCode : WordUse → Code
 | .writtenRecord .. => .writtenRecord
 | .sectionReference .. => .sectionReference
 | .tenseScope .. => .tenseScope
 | .genderScope .. => .genderScope
 | .stateSpouse .. => .stateSpouse
 | .numberScope .. => .numberScope
 | .cityScope .. => .cityScope
 | .countyScope .. => .countyScope
 | .modalVerb .. => .modalVerb
 | .affirmedOath .. => .affirmedOath
 | .signedMark .. => .signedMark
 | .civilPerson .. => .civilPerson
 | .stateController => .stateController
 | .localAuditor .. => .localAuditor
 | .propertyAssessee .. => .propertyAssessee
 | .partnershipScope .. => .partnershipScope

theorem wordSense_every_paragraph (x : WordUse) :
    coveredRows (meanings x) (wordSenseCode x).words ∧
    consequence ⟨wordSenseCode x,some true,.wordSense x⟩ = .effect (.wordSense (decidePlan (meanings x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def titleTransitionCode : FederalContinuity → Code
 | .resolvingConflict .. => .resolvingConflict
 | .underOldTitle .. => .underOldTitle
 | .federalDepositary .. => .federalDepositary
 | .landRedemption .. => .landRedemption

theorem titleTransition_every_paragraph (x : FederalContinuity) :
    coveredRows (federalContinuity x) (titleTransitionCode x).words ∧
    consequence ⟨titleTransitionCode x,some true,.titleTransition x⟩ = .effect (.titleTransition (decidePlan (federalContinuity x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localProcedureCode : RevenueAction → Code
 | .medicalMaterial .. => .medicalMaterial
 | .mistakenPayment .. => .mistakenPayment
 | .specialPopulation .. => .specialPopulation
 | .internetAndNewspaper .. => .internetAndNewspaper
 | .readjustedCharge .. => .readjustedCharge

theorem localProcedure_every_paragraph (x : RevenueAction) :
    coveredRows (procedureSchedule x) (localProcedureCode x).words ∧
    consequence ⟨localProcedureCode x,some true,.localProcedure x⟩ = .effect (.localProcedure (decidePlan (procedureSchedule x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def boardPlanCode : PublicBody → Code
 | .agencyRole .. => .agencyRole
 | .transferredJob .. => .transferredJob
 | .boardPrecedent .. => .boardPrecedent
 | .newExpenditure .. => .newExpenditure

theorem boardPlan_every_paragraph (x : PublicBody) :
    coveredRows (authoritySchedule x) (boardPlanCode x).words ∧
    consequence ⟨boardPlanCode x,some true,.boardPlan x⟩ = .effect (.boardPlan (decidePlan (authoritySchedule x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mandatedStudiesCode : Studies → Code
 | .consolidateAdministration .. => .consolidateAdministration
 | .originalFilm840 .. => .originalFilm840
 | .originalFilm841 .. => .originalFilm841
 | .filmAndDiversity .. => .filmAndDiversity
 | .historicCredits .. => .historicCredits

theorem mandatedStudies_every_paragraph (x : Studies) :
    coveredRows (studies x) (mandatedStudiesCode x).words ∧
    consequence ⟨mandatedStudiesCode x,some true,.mandatedStudies x⟩ = .effect (.mandatedStudies (decidePlan (studies x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def amendedStateCode : ChangedFiling → Code
 | .replacementReturns .. => .replacementReturns
 | .oldElection .. => .oldElection
 | .deceasedAmendment .. => .deceasedAmendment
 | .stateElectionBars .. => .stateElectionBars
 | .refundCodeDate .. => .refundCodeDate
 | .assessmentCodeDate .. => .assessmentCodeDate
 | .actualJointDate .. => .actualJointDate
 | .largerJointBill .. => .largerJointBill
 | .formerSeparate .. => .formerSeparate

theorem amendedState_every_paragraph (x : ChangedFiling) :
    coveredRows (changedFiling x) (amendedStateCode x).words ∧
    consequence ⟨amendedStateCode x,some true,.amendedState x⟩ = .effect (.amendedState (decidePlan (changedFiling x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def filingProfileCode : JointReading → Code
 | .federalFamily .. => .federalFamily
 | .stateFamily .. => .stateFamily
 | .commonYearEnd .. => .commonYearEnd
 | .commonLiability .. => .commonLiability

theorem filingProfile_every_paragraph (x : JointReading) :
    coveredRows (jointStatute x) (filingProfileCode x).words ∧
    consequence ⟨filingProfileCode x,some true,.filingProfile x⟩ = .effect (.filingProfile (decidePlan (jointStatute x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def spousalReviewCode : FilerRelief → Code
 | .innocentFederal .. => .innocentFederal
 | .innocentState .. => .innocentState

theorem spousalReview_every_paragraph (x : FilerRelief) :
    coveredRows (assessInnocence x) (spousalReviewCode x).words ∧
    consequence ⟨spousalReviewCode x,some true,.spousalReview x⟩ = .effect (.spousalReview (decidePlan (assessInnocence x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def groupReviewCode : GroupInquiry → Code
 | .partnerGroup .. => .partnerGroup
 | .directorGroup .. => .directorGroup
 | .serviceGroup .. => .serviceGroup
 | .stateIdNumber .. => .stateIdNumber

theorem groupReview_every_paragraph (x : GroupInquiry) :
    coveredRows (groupStatutes x) (groupReviewCode x).words ∧
    consequence ⟨groupReviewCode x,some true,.groupReview x⟩ = .effect (.groupReview (decidePlan (groupStatutes x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dutyReviewCode : MandatoryReturn → Code
 | .reportIncome .. => .reportIncome
 | .omitComputedTax .. => .omitComputedTax
 | .reportSelfEmployment .. => .reportSelfEmployment
 | .executorReports .. => .executorReports
 | .annualGifts .. => .annualGifts

theorem dutyReview_every_paragraph (x : MandatoryReturn) :
    coveredRows (selectedReturn x) (dutyReviewCode x).words ∧
    consequence ⟨dutyReviewCode x,some true,.dutyReview x⟩ = .effect (.dutyReview (decidePlan (selectedReturn x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxpayerDutyCode : StateFiler → Code
 | .stateIncomeReport .. => .stateIncomeReport
 | .reportForPrincipal .. => .reportForPrincipal
 | .reportDecedent .. => .reportDecedent
 | .reportIncapacity .. => .reportIncapacity
 | .exemptTrustReturn .. => .exemptTrustReturn
 | .severalFiduciaries .. => .severalFiduciaries
 | .responsibilitiesOfFiduciary .. => .responsibilitiesOfFiduciary

theorem taxpayerDuty_every_paragraph (x : StateFiler) :
    coveredRows (stateFilingPlan x) (taxpayerDutyCode x).words ∧
    consequence ⟨taxpayerDutyCode x,some true,.taxpayerDuty x⟩ = .effect (.taxpayerDuty (decidePlan (stateFilingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def formContentsCode : ReturnForm → Code
 | .charitiesOnSchedule .. => .charitiesOnSchedule
 | .lowCostCoverage .. => .lowCostCoverage
 | .annualOrganQuestion .. => .annualOrganQuestion
 | .registryDisclosure .. => .registryDisclosure
 | .withholdingReturns .. => .withholdingReturns

theorem formContents_every_paragraph (x : ReturnForm) :
    coveredRows (formDesign x) (formContentsCode x).words ∧
    consequence ⟨formContentsCode x,some true,.formContents x⟩ = .effect (.formContents (decidePlan (formDesign x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def lastDayCode : FilingDates → Code
 | .documentTimes .. => .documentTimes
 | .incomeTimes .. => .incomeTimes
 | .transferCutoff .. => .transferCutoff
 | .extensionGranted .. => .extensionGranted
 | .payAtFiling .. => .payAtFiling
 | .firstBusinessDay .. => .firstBusinessDay
 | .californiaYearEnd .. => .californiaYearEnd
 | .californiaExtension .. => .californiaExtension

theorem lastDay_every_paragraph (x : FilingDates) :
    coveredRows (datesForReturns x) (lastDayCode x).words ∧
    consequence ⟨lastDayCode x,some true,.lastDay x⟩ = .effect (.lastDay (decidePlan (datesForReturns x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def serviceClockCode : ServiceTime → Code
 | .combatPeriod .. => .combatPeriod
 | .stateAdoptsCombat .. => .stateAdoptsCombat
 | .stateAbroad .. => .stateAbroad

theorem serviceClock_every_paragraph (x : ServiceTime) :
    coveredRows (militaryTime x) (serviceClockCode x).words ∧
    consequence ⟨serviceClockCode x,some true,.serviceClock x⟩ = .effect (.serviceClock (decidePlan (militaryTime x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def disasterTimeCode : EmergencyPlan → Code
 | .federalDisaster .. => .federalDisaster
 | .stateDisaster .. => .stateDisaster

theorem disasterTime_every_paragraph (x : EmergencyPlan) :
    coveredRows (emergencies x) (disasterTimeCode x).words ∧
    consequence ⟨disasterTimeCode x,some true,.disasterTime x⟩ = .effect (.disasterTime (decidePlan (emergencies x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def filingMediaCode : MediaQuery → Code
 | .federalMedium .. => .federalMedium
 | .stateMedium .. => .stateMedium
 | .businessMedium .. => .businessMedium

theorem filingMedia_every_paragraph (x : MediaQuery) :
    coveredRows (returnsMedium x) (filingMediaCode x).words ∧
    consequence ⟨filingMediaCode x,some true,.filingMedia x⟩ = .effect (.filingMedia (decidePlan (returnsMedium x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def signatureRulesCode : Signing → Code
 | .signingOptions .. => .signingOptions
 | .corporateSigner .. => .corporateSigner
 | .partnershipSigner .. => .partnershipSigner
 | .nameOnDocument .. => .nameOnDocument
 | .verification6065 .. => .verification6065
 | .verifiedState .. => .verifiedState
 | .electronicState .. => .electronicState
 | .compulsoryDisclosure .. => .compulsoryDisclosure
 | .electronicUnderChapter9 .. => .electronicUnderChapter9

theorem signatureRules_every_paragraph (x : Signing) :
    coveredRows (signatures x) (signatureRulesCode x).words ∧
    consequence ⟨signatureRulesCode x,some true,.signatureRules x⟩ = .effect (.signatureRules (decidePlan (signatures x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def returnDocumentsCode : TaxDocuments → Code
 | .requiredRecords .. => .requiredRecords
 | .officerPrepares .. => .officerPrepares
 | .requestedPeriod .. => .requestedPeriod
 | .registrationOfPreparers .. => .registrationOfPreparers
 | .preparerRetains .. => .preparerRetains
 | .stateRetains .. => .stateRetains
 | .federalFractions .. => .federalFractions
 | .stateFractions .. => .stateFractions
 | .recordedAssessment .. => .recordedAssessment

theorem returnDocuments_every_paragraph (x : TaxDocuments) :
    coveredRows (statements x) (returnDocumentsCode x).words ∧
    consequence ⟨returnDocumentsCode x,some true,.returnDocuments x⟩ = .effect (.returnDocuments (decidePlan (statements x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def postAssessmentCode : FederalCorrection → Code
 | .changesToReport .. => .changesToReport
 | .timelyFederalChange .. => .timelyFederalChange
 | .lateFederalChange .. => .lateFederalChange
 | .refundAfterChange .. => .refundAfterChange

theorem postAssessment_every_paragraph (x : FederalCorrection) :
    coveredRows (changesAndRelief x) (postAssessmentCode x).words ∧
    consequence ⟨postAssessmentCode x,some true,.postAssessment x⟩ = .effect (.postAssessment (decidePlan (changesAndRelief x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

structure PrintedContract where
  focus : ConstructionFocus
  reading : Interpretation library (sectionPlan focus).article

def printedContracts : List PrintedContract := [
   ⟨.actTitle,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.actTitle)⟩,
   ⟨.existingProvision,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.existingProvision true true true)⟩,
   ⟨.officeAtCommencement,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.officeAtCommencement true true true)⟩,
   ⟨.pendingProceeding,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.pendingProceeding true false true)⟩,
   ⟨.generalProvisions,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.generalProvisions true)⟩,
   ⟨.codeHeadings,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.codeHeadings true)⟩,
   ⟨.deputyMayAct,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.deputyMayAct true true false true)⟩,
   ⟨.incorporatedLaw,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.incorporatedLaw true)⟩,
   ⟨.informality,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.informality true false true)⟩,
   ⟨.ordinaryMail,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.ordinaryMail true false)⟩,
   ⟨.unseveredRemainder,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.unseveredRemainder true)⟩,
   ⟨.codeCommencement,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.codeCommencement true)⟩,
   ⟨.chooseCounty,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.chooseCounty true true)⟩,
   ⟨.sisterState,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.sisterState true false)⟩,
   ⟨.sueAcrossStates,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.sueAcrossStates 2 8 true true true true)⟩,
   ⟨.certifiedMail,interpretationOf library continuityCode preliminary
      .continuity .continuity continuity_every_paragraph (.certifiedMail true false true)⟩,
   ⟨.writtenRecord,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.writtenRecord true true .petition true false)⟩,
   ⟨.sectionReference,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.sectionReference (some "Family Code") "12.2" none)⟩,
   ⟨.tenseScope,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.tenseScope .future .past)⟩,
   ⟨.genderScope,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.genderScope .masculine .neuter)⟩,
   ⟨.stateSpouse,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.stateSpouse false true)⟩,
   ⟨.numberScope,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.numberScope true false)⟩,
   ⟨.cityScope,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.cityScope .cityAndCounty)⟩,
   ⟨.countyScope,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.countyScope .cityAndCounty)⟩,
   ⟨.modalVerb,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.modalVerb "Shall")⟩,
   ⟨.affirmedOath,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.affirmedOath false false true true false)⟩,
   ⟨.signedMark,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.signedMark true false)⟩,
   ⟨.civilPerson,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.civilPerson 2 .bankruptcyTrustee)⟩,
   ⟨.stateController,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.stateController)⟩,
   ⟨.localAuditor,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.localAuditor .county "treasurer")⟩,
   ⟨.propertyAssessee,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.propertyAssessee true)⟩,
   ⟨.partnershipScope,interpretationOf library wordSenseCode meanings
      .wordSense .wordSense wordSense_every_paragraph (.partnershipScope 1 .foreignLLP true)⟩,
   ⟨.resolvingConflict,interpretationOf library titleTransitionCode federalContinuity
      .titleTransition .titleTransition titleTransition_every_paragraph (CodeConstructionLaw.grandfather true)⟩,
   ⟨.underOldTitle,interpretationOf library titleTransitionCode federalContinuity
      .titleTransition .titleTransition titleTransition_every_paragraph (.underOldTitle ⟨true,true,true,true,true,true,true,true⟩)⟩,
   ⟨.federalDepositary,interpretationOf library titleTransitionCode federalContinuity
      .titleTransition .titleTransition titleTransition_every_paragraph (.federalDepositary true true true)⟩,
   ⟨.landRedemption,interpretationOf library titleTransitionCode federalContinuity
      .titleTransition .titleTransition titleTransition_every_paragraph (.landRedemption true true 980000000 true 800000)⟩,
   ⟨.medicalMaterial,interpretationOf library localProcedureCode procedureSchedule
      .localProcedure .localProcedure localProcedure_every_paragraph (.medicalMaterial .humanBloodProduct false false)⟩,
   ⟨.mistakenPayment,interpretationOf library localProcedureCode procedureSchedule
      .localProcedure .localProcedure localProcedure_every_paragraph (CodeConstructionLaw.twoRemittances true)⟩,
   ⟨.specialPopulation,interpretationOf library localProcedureCode procedureSchedule
      .localProcedure .localProcedure localProcedure_every_paragraph (.specialPopulation ⟨⟨1987,1,1⟩,⟨1991,1,1⟩,true,true,38925,[(103,100),(99,100)]⟩)⟩,
   ⟨.internetAndNewspaper,interpretationOf library localProcedureCode procedureSchedule
      .localProcedure .localProcedure localProcedure_every_paragraph (CodeConstructionLaw.publishedDays 9)⟩,
   ⟨.readjustedCharge,interpretationOf library localProcedureCode procedureSchedule
      .localProcedure .localProcedure localProcedure_every_paragraph (.readjustedCharge ⟨true,6000000,425,12,some ⟨1981,12,31⟩,4400,91200,96000,some ⟨1982,1,1⟩,700⟩)⟩,
   ⟨.agencyRole,interpretationOf library boardPlanCode authoritySchedule
      .boardPlan .boardPlan boardPlan_every_paragraph (.agencyRole ⟨⟨2025,5,14⟩,true,false,false,false⟩)⟩,
   ⟨.transferredJob,interpretationOf library boardPlanCode authoritySchedule
      .boardPlan .boardPlan boardPlan_every_paragraph (.transferredJob true true false)⟩,
   ⟨.boardPrecedent,interpretationOf library boardPlanCode authoritySchedule
      .boardPlan .boardPlan boardPlan_every_paragraph (CodeConstructionLaw.precedentCase true)⟩,
   ⟨.newExpenditure,interpretationOf library boardPlanCode authoritySchedule
      .boardPlan .boardPlan boardPlan_every_paragraph (CodeConstructionLaw.grossBill true)⟩,
   ⟨.consolidateAdministration,interpretationOf library mandatedStudiesCode studies
      .mandatedStudies .mandatedStudies mandatedStudies_every_paragraph (.consolidateAdministration true)⟩,
   ⟨.originalFilm840,interpretationOf library mandatedStudiesCode studies
      .mandatedStudies .mandatedStudies mandatedStudies_every_paragraph (.originalFilm840 ⟨true,true,true,true,false⟩)⟩,
   ⟨.originalFilm841,interpretationOf library mandatedStudiesCode studies
      .mandatedStudies .mandatedStudies mandatedStudies_every_paragraph (.originalFilm841 ⟨true,true,true,true,false⟩)⟩,
   ⟨.filmAndDiversity,interpretationOf library mandatedStudiesCode studies
      .mandatedStudies .mandatedStudies mandatedStudies_every_paragraph (.filmAndDiversity ⟨true,true,true,true,true⟩)⟩,
   ⟨.historicCredits,interpretationOf library mandatedStudiesCode studies
      .mandatedStudies .mandatedStudies mandatedStudies_every_paragraph (.historicCredits 2025)⟩,
   ⟨.replacementReturns,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.replacementReturns (CodeConstructionLaw.stateWindow false))⟩,
   ⟨.oldElection,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.oldElection (CodeConstructionLaw.stateWindow false))⟩,
   ⟨.deceasedAmendment,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.deceasedAmendment (CodeConstructionLaw.widowNoSignature))⟩,
   ⟨.stateElectionBars,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.stateElectionBars (CodeConstructionLaw.stateWindow false))⟩,
   ⟨.refundCodeDate,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.refundCodeDate (CodeConstructionLaw.stateWindow false))⟩,
   ⟨.assessmentCodeDate,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.assessmentCodeDate (CodeConstructionLaw.laterRefund))⟩,
   ⟨.actualJointDate,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.actualJointDate (CodeConstructionLaw.stateWindow false))⟩,
   ⟨.largerJointBill,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.largerJointBill (CodeConstructionLaw.stateWindow false))⟩,
   ⟨.formerSeparate,interpretationOf library amendedStateCode changedFiling
      .amendedState .amendedState amendedState_every_paragraph (.formerSeparate (CodeConstructionLaw.stateWindow false))⟩,
   ⟨.federalFamily,interpretationOf library filingProfileCode jointStatute
      .filingProfile .filingProfile filingProfile_every_paragraph (.federalFamily (CodeConstructionLaw.lateFamily false))⟩,
   ⟨.stateFamily,interpretationOf library filingProfileCode jointStatute
      .filingProfile .filingProfile filingProfile_every_paragraph (.stateFamily (CodeConstructionLaw.regularFile true))⟩,
   ⟨.commonYearEnd,interpretationOf library filingProfileCode jointStatute
      .filingProfile .filingProfile filingProfile_every_paragraph (.commonYearEnd (CodeConstructionLaw.deathAndFiling false))⟩,
   ⟨.commonLiability,interpretationOf library filingProfileCode jointStatute
      .filingProfile .filingProfile filingProfile_every_paragraph (.commonLiability (CodeConstructionLaw.deathAndFiling false))⟩,
   ⟨.innocentFederal,interpretationOf library spousalReviewCode assessInnocence
      .spousalReview .spousalReview spousalReview_every_paragraph (.innocentFederal (CodeConstructionLaw.spouseExample 11) CodeConstructionLaw.spouseWaiting)⟩,
   ⟨.innocentState,interpretationOf library spousalReviewCode assessInnocence
      .spousalReview .spousalReview spousalReview_every_paragraph (.innocentState (CodeConstructionLaw.spouseExample 10) CodeConstructionLaw.spouseWaiting (CodeConstructionLaw.federalGrant false))⟩,
   ⟨.partnerGroup,interpretationOf library groupReviewCode groupStatutes
      .groupReview .groupReview groupReview_every_paragraph (.partnerGroup (CodeConstructionLaw.mixedGroups 680001))⟩,
   ⟨.directorGroup,interpretationOf library groupReviewCode groupStatutes
      .groupReview .groupReview groupReview_every_paragraph (.directorGroup (CodeConstructionLaw.directorFacts))⟩,
   ⟨.serviceGroup,interpretationOf library groupReviewCode groupStatutes
      .groupReview .groupReview groupReview_every_paragraph (.serviceGroup (CodeConstructionLaw.serviceOnly true))⟩,
   ⟨.stateIdNumber,interpretationOf library groupReviewCode groupStatutes
      .groupReview .groupReview groupReview_every_paragraph (.stateIdNumber 2025 CodeConstructionLaw.nraWorker true false)⟩,
   ⟨.reportIncome,interpretationOf library dutyReviewCode selectedReturn
      .dutyReview .dutyReview dutyReview_every_paragraph (.reportIncome (CodeConstructionLaw.gainDespiteExclusion))⟩,
   ⟨.omitComputedTax,interpretationOf library dutyReviewCode selectedReturn
      .dutyReview .dutyReview dutyReview_every_paragraph (.omitComputedTax ⟨false,false,true,9900,100,true,false⟩)⟩,
   ⟨.reportSelfEmployment,interpretationOf library dutyReviewCode selectedReturn
      .dutyReview .dutyReview dutyReview_every_paragraph (.reportSelfEmployment false 11054295 (some CodeConstructionLaw.pairedMinimum))⟩,
   ⟨.executorReports,interpretationOf library dutyReviewCode selectedReturn
      .dutyReview .dutyReview dutyReview_every_paragraph (.executorReports (CodeConstructionLaw.estateOnBoundary))⟩,
   ⟨.annualGifts,interpretationOf library dutyReviewCode selectedReturn
      .dutyReview .dutyReview dutyReview_every_paragraph (.annualGifts [⟨false,false,true,true,true,false⟩])⟩,
   ⟨.stateIncomeReport,interpretationOf library taxpayerDutyCode stateFilingPlan
      .taxpayerDuty .taxpayerDuty taxpayerDuty_every_paragraph (.stateIncomeReport (CodeConstructionLaw.thresholdFamily 18712))⟩,
   ⟨.reportForPrincipal,interpretationOf library taxpayerDutyCode stateFilingPlan
      .taxpayerDuty .taxpayerDuty taxpayerDuty_every_paragraph (.reportForPrincipal (CodeConstructionLaw.trustAgent))⟩,
   ⟨.reportDecedent,interpretationOf library taxpayerDutyCode stateFilingPlan
      .taxpayerDuty .taxpayerDuty taxpayerDuty_every_paragraph (.reportDecedent ⟨true,true,false,false⟩)⟩,
   ⟨.reportIncapacity,interpretationOf library taxpayerDutyCode stateFilingPlan
      .taxpayerDuty .taxpayerDuty taxpayerDuty_every_paragraph (.reportIncapacity ⟨true,false,true,true⟩)⟩,
   ⟨.exemptTrustReturn,interpretationOf library taxpayerDutyCode stateFilingPlan
      .taxpayerDuty .taxpayerDuty taxpayerDuty_every_paragraph (CodeConstructionLaw.businessTrust 1001)⟩,
   ⟨.severalFiduciaries,interpretationOf library taxpayerDutyCode stateFilingPlan
      .taxpayerDuty .taxpayerDuty taxpayerDuty_every_paragraph (.severalFiduciaries ⟨true,3,true,true⟩)⟩,
   ⟨.responsibilitiesOfFiduciary,interpretationOf library taxpayerDutyCode stateFilingPlan
      .taxpayerDuty .taxpayerDuty taxpayerDuty_every_paragraph (.responsibilitiesOfFiduciary (CodeConstructionLaw.trustAgent))⟩,
   ⟨.charitiesOnSchedule,interpretationOf library formContentsCode formDesign
      .formContents .formContents formContents_every_paragraph (.charitiesOnSchedule true)⟩,
   ⟨.lowCostCoverage,interpretationOf library formContentsCode formDesign
      .formContents .formContents formContents_every_paragraph (.lowCostCoverage 2025 true true)⟩,
   ⟨.annualOrganQuestion,interpretationOf library formContentsCode formDesign
      .formContents .formContents formContents_every_paragraph (.annualOrganQuestion ⟨2025,true,⟨2026,3,5⟩,false⟩)⟩,
   ⟨.registryDisclosure,interpretationOf library formContentsCode formDesign
      .formContents .formContents formContents_every_paragraph (.registryDisclosure (CodeConstructionLaw.registeredConsent true))⟩,
   ⟨.withholdingReturns,interpretationOf library formContentsCode formDesign
      .formContents .formContents formContents_every_paragraph (.withholdingReturns true)⟩,
   ⟨.documentTimes,interpretationOf library lastDayCode datesForReturns
      .lastDay .lastDay lastDay_every_paragraph (.documentTimes 2025 true true false CodeConstructionLaw.emptyCalendar)⟩,
   ⟨.incomeTimes,interpretationOf library lastDayCode datesForReturns
      .lastDay .lastDay lastDay_every_paragraph (.incomeTimes (CodeConstructionLaw.juneCorporation))⟩,
   ⟨.transferCutoff,interpretationOf library lastDayCode datesForReturns
      .lastDay .lastDay lastDay_every_paragraph (.transferCutoff (CodeConstructionLaw.donorDates))⟩,
   ⟨.extensionGranted,interpretationOf library lastDayCode datesForReturns
      .lastDay .lastDay lastDay_every_paragraph (.extensionGranted (CodeConstructionLaw.corporateTiming false))⟩,
   ⟨.payAtFiling,interpretationOf library lastDayCode datesForReturns
      .lastDay .lastDay lastDay_every_paragraph (.payAtFiling true false ⟨2026,4,15⟩ true (some ⟨2026,5,8⟩) CodeConstructionLaw.emptyCalendar)⟩,
   ⟨.firstBusinessDay,interpretationOf library lastDayCode datesForReturns
      .lastDay .lastDay lastDay_every_paragraph (.firstBusinessDay ⟨2026,1,31⟩ ⟨2026,2,3⟩ none ⟨[],true,[⟨2026,2,2⟩]⟩)⟩,
   ⟨.californiaYearEnd,interpretationOf library lastDayCode datesForReturns
      .lastDay .lastDay lastDay_every_paragraph (.californiaYearEnd ⟨2025,12,31⟩ [])⟩,
   ⟨.californiaExtension,interpretationOf library lastDayCode datesForReturns
      .lastDay .lastDay lastDay_every_paragraph (.californiaExtension (CodeConstructionLaw.automaticOctober))⟩,
   ⟨.combatPeriod,interpretationOf library serviceClockCode militaryTime
      .serviceClock .serviceClock serviceClock_every_paragraph (.combatPeriod (CodeConstructionLaw.injuredFiler false))⟩,
   ⟨.stateAdoptsCombat,interpretationOf library serviceClockCode militaryTime
      .serviceClock .serviceClock serviceClock_every_paragraph (.stateAdoptsCombat (CodeConstructionLaw.injuredFiler true) ⟨2026,4,15⟩)⟩,
   ⟨.stateAbroad,interpretationOf library serviceClockCode militaryTime
      .serviceClock .serviceClock serviceClock_every_paragraph (.stateAbroad true true true (.stepUnder 19306) (some ⟨2026,2,27⟩))⟩,
   ⟨.federalDisaster,interpretationOf library disasterTimeCode emergencies
      .disasterTime .disasterTime disasterTime_every_paragraph (.federalDisaster (CodeConstructionLaw.disasterExample 25))⟩,
   ⟨.stateDisaster,interpretationOf library disasterTimeCode emergencies
      .disasterTime .disasterTime disasterTime_every_paragraph (.stateDisaster (CodeConstructionLaw.expiresFirst true))⟩,
   ⟨.federalMedium,interpretationOf library filingMediaCode returnsMedium
      .filingMedia .filingMedia filingMedia_every_paragraph (.federalMedium (CodeConstructionLaw.preparerScenario 10))⟩,
   ⟨.stateMedium,interpretationOf library filingMediaCode returnsMedium
      .filingMedia .filingMedia filingMedia_every_paragraph (.stateMedium (CodeConstructionLaw.caPreparer 25))⟩,
   ⟨.businessMedium,interpretationOf library filingMediaCode returnsMedium
      .filingMedia .filingMedia filingMedia_every_paragraph (.businessMedium (CodeConstructionLaw.entityApplicant false))⟩,
   ⟨.signingOptions,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.signingOptions ⟨true,false,false,false,true,true,true,true⟩)⟩,
   ⟨.corporateSigner,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.corporateSigner true true .treasurer)⟩,
   ⟨.partnershipSigner,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.partnershipSigner true 1)⟩,
   ⟨.nameOnDocument,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.nameOnDocument true)⟩,
   ⟨.verification6065,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.verification6065 true false)⟩,
   ⟨.verifiedState,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.verifiedState true false)⟩,
   ⟨.electronicState,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.electronicState (CodeConstructionLaw.signerCA false))⟩,
   ⟨.compulsoryDisclosure,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.compulsoryDisclosure true true)⟩,
   ⟨.electronicUnderChapter9,interpretationOf library signatureRulesCode signatures
      .signatureRules .signatureRules signatureRules_every_paragraph (.electronicUnderChapter9 true)⟩,
   ⟨.requiredRecords,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.requiredRecords true true true)⟩,
   ⟨.officerPrepares,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.officerPrepares ⟨true,false,true,false⟩ true)⟩,
   ⟨.requestedPeriod,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.requestedPeriod true false)⟩,
   ⟨.registrationOfPreparers,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.registrationOfPreparers ⟨2026,7,1⟩ true true false CodeConstructionLaw.emptyCalendar)⟩,
   ⟨.preparerRetains,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.preparerRetains (CodeConstructionLaw.personalCopy))⟩,
   ⟨.stateRetains,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.stateRetains (CodeConstructionLaw.personalCopy))⟩,
   ⟨.federalFractions,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.federalFractions .nearestDollar false [149,149])⟩,
   ⟨.stateFractions,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.stateFractions .nearestDollar false [149,149])⟩,
   ⟨.recordedAssessment,interpretationOf library returnDocumentsCode statements
      .returnDocuments .returnDocuments returnDocuments_every_paragraph (.recordedAssessment true)⟩,
   ⟨.changesToReport,interpretationOf library postAssessmentCode changesAndRelief
      .postAssessment .postAssessment postAssessment_every_paragraph (.changesToReport (CodeConstructionLaw.exampleCorrection))⟩,
   ⟨.timelyFederalChange,interpretationOf library postAssessmentCode changesAndRelief
      .postAssessment .postAssessment postAssessment_every_paragraph (.timelyFederalChange (CodeConstructionLaw.exampleCorrection))⟩,
   ⟨.lateFederalChange,interpretationOf library postAssessmentCode changesAndRelief
      .postAssessment .postAssessment postAssessment_every_paragraph (.lateFederalChange {CodeConstructionLaw.exampleCorrection with event:=.filedFederalAmendment})⟩,
   ⟨.refundAfterChange,interpretationOf library postAssessmentCode changesAndRelief
      .postAssessment .postAssessment postAssessment_every_paragraph (.refundAfterChange (CodeConstructionLaw.exampleCorrection))⟩]

theorem genuine_paragraph_readings (pages : ConstructionFocus → Paragraphs.Page)
   (bound : LocalCases.allBound sectionPlan pages) (c : PrintedContract) :
    CoversSource library (pages c.focus) (sectionPlan c.focus).article c.reading :=
  every_answer_on_record _ _ _ _ (bound c.focus).2.2
end TaxLaw.CodeConstructionLaw

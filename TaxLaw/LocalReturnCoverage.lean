import TaxLaw.ReturnsAndCollectionRules
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open LocalCases (LocalRule allBound)

inductive ReturnFocus where
  | quarterPayment | quarterReport | grossReport | sendWithTax | agreedPeriod
  | leasedProperty | payDirect | airportData | substantialError | creditor
  | emergencyPeriod | excusablePenalty | excusableInterest | agencyError | leaseInjunction
  | reliedWriting | localPeriods | advanceNotice | fuelShare | dealerShare
  | advanceDay | creditQuarter | basisRecords | advanceServed | lateAdvance
  | missedAdvance | negligentAdvance | cappedPenalty | dailyRelief | interestInstead
  | unremittedTax | spousalRelief | eftPayment | signedTransmission | wrongMethod
  | wireMethod | wholesaleCapacity | fuelDebt | fuelRecords | fuelDeadline
  | fuelLate | badAccount | farmPurchase | supplierGuarantee | sellerGuarantee
  | closingGuarantee | authority | careless | fraud | foreignPlate
  | noReport | noReportFraud | noReportPlate | immediate | assessInterest
  | crossPeriod | noReportOffset | noReportInterest | yearsNotice | outRetailer
  | localBuyer | stored2019 | estateDemand | oldPartner | spousalLimit
  | writtenConsent | properDelivery | noticeEstimate | noticeJeopardy | noticeDecision
  | thirtyDays | reconsideration | orderFinal | finalDebt | claimIncrease
  | jeopardyFinal | securityPetition | administrativeReview | depositFrozen | recurringLevy
  | employerLiable | sueToCollect | attorneyGeneral | attachment | presumptive
  | serveRetailer | certificateDebt | entryDebt | countyDebt | saleProcess
  | lienRelease | personalServices | lienDate | issueWrit | payCosts
  | collectCosts | takeAssets | announceSale | auctionTitle | auctionRemainder
  | stockPurchased | buyerDebt | secureDebt | enforceBuyer | companyOfficer
  | newCompanyUse | planTerms | planStatement | planNotice | controllerRecords
  | multipleRemedies | actForPeople | privateCollection | assetsUnderFirm | recoveryFee
  | sendPayrollOrder | delegation | collectOtherDebt | usRefund | stateRefund
  | salesRefund | deemedPaid | stateEstimate | fourYearClaim | federalOffset
  | stateOffset | notOwed | excessOverpaid | installmentsExcess | reviewBar
  | schedulingDay | estateRefund | benefitsExclusion | jointCommittee | carryDeadline
  | irsErroneousReply | ftbOpinion | impliedRequest | signedExtension | unsignedExtension
  | lateStateCredit | ftbAgreement | statutorySalesClaim | enforcedSalesClaim | certifyExcess
  | customerExcess | mobileHomeOverpayment | vendorProof | illegalAmount | refundMonthly
  | carelessness | laterPayments | claimWaived | denialNotice | inLieuRefund
  | smogFund | undoErroneous | countyForum | prosecuteError | causedError
  | payByPermit | wrongAllocation | selfAssessEarlier | selfAssessDigital | enforcePart
  | retailGrocery | appointOfficers | keepBooks | examineBooks | custodianReport
  | mailingCertificate | salesIncentive | inspectLocal | recordsMisuse | preparerSecrecy
  | licenseAccess | contractAccess | listedArrears | salesPardon | incomePardon
  | salesTerms | incomeTerms | amnestySales | amnestyIncome | amendSalesClaim
  | amendIncomeClaim | salesPastDue | incomePastDue | salesOldPlan | incomeOldPlan
  | incomeNoInterest | incomeForms | remissionForms | publicProgram | salesNotice
  | incomeNotice | managedAssignment | auditPrerequisites | assignedReview | freeToInspect
  | halfInterestAfterAudit | salesRightsTitle | legislativeAim | applicationOfBill | taxAdvocate
  | salesEducation | complianceReport | simpleExplanation | quotaBan | contactQuality
  | delayReview | recordingNotice | discipline | cdtfaLevy | returnedProperty
  | ftbLevy | salesExemptLevy | incomeExemptLevy | salesBankFee | incomeBankFee
  | lienCorrection | incomeLien | permitMail | federalLien | challengeValue
  | ownerReview | hardshipLevy | failureToRelease | collectionHarm | salesDamages
  | incomeDamages | irsExchanged | ftbExchanged | irsPrivilege | salesPrivilege
  | incomePrivilege | federalCosts | salesCosts | incomeCosts | feesOnAppeal
  | incomeAppealFees | irsClosing | ftbClosing | irsCompromise | referralAppeals
  | ftbSettlement | salesSettlement | ftbCompromise | expandedSales | limitedSales
  | depositRetail | fiscalFund | quarterlyNet | dieselTransfer | venueFund
  | trafficRelief | noCityFunds | investLater | financeOrder | highwayAll
  | deferredEarlier | deferredHighway | deferredLater | continuousFund | falseFiling
  | generalOffense | rollingFelony | deviceOffenses | criminalCalendar | missingPermit
  | courtRestitution | sameQuarter
  deriving DecidableEq

def checkedItems : List ReturnFocus :=
  [.quarterPayment,.quarterReport,.grossReport,.sendWithTax,.agreedPeriod,
   .leasedProperty,.payDirect,.airportData,.substantialError,.creditor,
   .emergencyPeriod,.excusablePenalty,.excusableInterest,.agencyError,.leaseInjunction,
   .reliedWriting,.localPeriods,.advanceNotice,.fuelShare,.dealerShare,
   .advanceDay,.creditQuarter,.basisRecords,.advanceServed,.lateAdvance,
   .missedAdvance,.negligentAdvance,.cappedPenalty,.dailyRelief,.interestInstead,
   .unremittedTax,.spousalRelief,.eftPayment,.signedTransmission,.wrongMethod,
   .wireMethod,.wholesaleCapacity,.fuelDebt,.fuelRecords,.fuelDeadline,
   .fuelLate,.badAccount,.farmPurchase,.supplierGuarantee,.sellerGuarantee,
   .closingGuarantee,.authority,.careless,.fraud,.foreignPlate,
   .noReport,.noReportFraud,.noReportPlate,.immediate,.assessInterest,
   .crossPeriod,.noReportOffset,.noReportInterest,.yearsNotice,.outRetailer,
   .localBuyer,.stored2019,.estateDemand,.oldPartner,.spousalLimit,
   .writtenConsent,.properDelivery,.noticeEstimate,.noticeJeopardy,.noticeDecision,
   .thirtyDays,.reconsideration,.orderFinal,.finalDebt,.claimIncrease,
   .jeopardyFinal,.securityPetition,.administrativeReview,.depositFrozen,.recurringLevy,
   .employerLiable,.sueToCollect,.attorneyGeneral,.attachment,.presumptive,
   .serveRetailer,.certificateDebt,.entryDebt,.countyDebt,.saleProcess,
   .lienRelease,.personalServices,.lienDate,.issueWrit,.payCosts,
   .collectCosts,.takeAssets,.announceSale,.auctionTitle,.auctionRemainder,
   .stockPurchased,.buyerDebt,.secureDebt,.enforceBuyer,.companyOfficer,
   .newCompanyUse,.planTerms,.planStatement,.planNotice,.controllerRecords,
   .multipleRemedies,.actForPeople,.privateCollection,.assetsUnderFirm,.recoveryFee,
   .sendPayrollOrder,.delegation,.collectOtherDebt,.usRefund,.stateRefund,
   .salesRefund,.deemedPaid,.stateEstimate,.fourYearClaim,.federalOffset,
   .stateOffset,.notOwed,.excessOverpaid,.installmentsExcess,.reviewBar,
   .schedulingDay,.estateRefund,.benefitsExclusion,.jointCommittee,.carryDeadline,
   .irsErroneousReply,.ftbOpinion,.impliedRequest,.signedExtension,.unsignedExtension,
   .lateStateCredit,.ftbAgreement,.statutorySalesClaim,.enforcedSalesClaim,.certifyExcess,
   .customerExcess,.mobileHomeOverpayment,.vendorProof,.illegalAmount,.refundMonthly,
   .carelessness,.laterPayments,.claimWaived,.denialNotice,.inLieuRefund,
   .smogFund,.undoErroneous,.countyForum,.prosecuteError,.causedError,
   .payByPermit,.wrongAllocation,.selfAssessEarlier,.selfAssessDigital,.enforcePart,
   .retailGrocery,.appointOfficers,.keepBooks,.examineBooks,.custodianReport,
   .mailingCertificate,.salesIncentive,.inspectLocal,.recordsMisuse,.preparerSecrecy,
   .licenseAccess,.contractAccess,.listedArrears,.salesPardon,.incomePardon,
   .salesTerms,.incomeTerms,.amnestySales,.amnestyIncome,.amendSalesClaim,
   .amendIncomeClaim,.salesPastDue,.incomePastDue,.salesOldPlan,.incomeOldPlan,
   .incomeNoInterest,.incomeForms,.remissionForms,.publicProgram,.salesNotice,
   .incomeNotice,.managedAssignment,.auditPrerequisites,.assignedReview,.freeToInspect,
   .halfInterestAfterAudit,.salesRightsTitle,.legislativeAim,.applicationOfBill,.taxAdvocate,
   .salesEducation,.complianceReport,.simpleExplanation,.quotaBan,.contactQuality,
   .delayReview,.recordingNotice,.discipline,.cdtfaLevy,.returnedProperty,
   .ftbLevy,.salesExemptLevy,.incomeExemptLevy,.salesBankFee,.incomeBankFee,
   .lienCorrection,.incomeLien,.permitMail,.federalLien,.challengeValue,
   .ownerReview,.hardshipLevy,.failureToRelease,.collectionHarm,.salesDamages,
   .incomeDamages,.irsExchanged,.ftbExchanged,.irsPrivilege,.salesPrivilege,
   .incomePrivilege,.federalCosts,.salesCosts,.incomeCosts,.feesOnAppeal,
   .incomeAppealFees,.irsClosing,.ftbClosing,.irsCompromise,.referralAppeals,
   .ftbSettlement,.salesSettlement,.ftbCompromise,.expandedSales,.limitedSales,
   .depositRetail,.fiscalFund,.quarterlyNet,.dieselTransfer,.venueFund,
   .trafficRelief,.noCityFunds,.investLater,.financeOrder,.highwayAll,
   .deferredEarlier,.deferredHighway,.deferredLater,.continuousFund,.falseFiling,
   .generalOffense,.rollingFelony,.deviceOffenses,.criminalCalendar,.missingPermit,
   .courtRestitution,.sameQuarter]

def sectionPlan : ReturnFocus → LocalRule library
  | .quarterPayment =>
     ⟨"CA:6451@RTC6451.1947567",.quarterPayment,_,_,Question.filing,Reply.filing,
       casesFor (filingRule "6451"),fun x => congrArg (Option.map Reply.filing) (resolve_by_cases (filingRule "6451") x)⟩
  | .quarterReport =>
     ⟨"CA:6452@RTC6452.20009234",.quarterReport,_,_,Question.filing,Reply.filing,
       casesFor (filingRule "6452"),fun x => congrArg (Option.map Reply.filing) (resolve_by_cases (filingRule "6452") x)⟩
  | .grossReport =>
     ⟨"CA:6453@RTC6453.20107213",.grossReport,_,_,Question.filing,Reply.filing,
       casesFor (filingRule "6453"),fun x => congrArg (Option.map Reply.filing) (resolve_by_cases (filingRule "6453") x)⟩
  | .sendWithTax =>
     ⟨"CA:6454@RTC6454.19998652",.sendWithTax,_,_,Question.filing,Reply.filing,
       casesFor (filingRule "6454"),fun x => congrArg (Option.map Reply.filing) (resolve_by_cases (filingRule "6454") x)⟩
  | .agreedPeriod =>
     ⟨"CA:6455@RTC6455.1986136114",.agreedPeriod,_,_,Question.filing,Reply.filing,
       casesFor (filingRule "6455"),fun x => congrArg (Option.map Reply.filing) (resolve_by_cases (filingRule "6455") x)⟩
  | .leasedProperty =>
     ⟨"CA:6457@RTC6457.19652",.leasedProperty,_,_,Question.filing,Reply.filing,
       casesFor (filingRule "6457"),fun x => congrArg (Option.map Reply.filing) (resolve_by_cases (filingRule "6457") x)⟩
  | .payDirect =>
     ⟨"CA:6452.2@RTC6452.2.20122001",.payDirect,_,_,Question.useRoute,Reply.useRoute,
       casesFor (useDestination "6452.2"),fun x => congrArg (Option.map Reply.useRoute) (resolve_by_cases (useDestination "6452.2") x)⟩
  | .airportData =>
     ⟨"CA:6452.05@RTC6452.05.2020176",.airportData,_,_,Question.aviation,Reply.aviation,
       casesFor (aviationRule "6452.05"),fun x => congrArg (Option.map Reply.aviation) (resolve_by_cases (aviationRule "6452.05") x)⟩
  | .substantialError =>
     ⟨"CA:6591.3@RTC6591.3.2020177",.substantialError,_,_,Question.aviation,Reply.aviation,
       casesFor (aviationRule "6591.3"),fun x => congrArg (Option.map Reply.aviation) (resolve_by_cases (aviationRule "6591.3") x)⟩
  | .creditor =>
     ⟨"CA:6459@RTC6459.20162571",.creditor,_,_,Question.timing,Reply.timing,
       casesFor (access "6459"),fun x => congrArg (Option.map Reply.timing) (resolve_by_cases (access "6459") x)⟩
  | .emergencyPeriod =>
     ⟨"CA:6459.5@RTC6459.5.20224743",.emergencyPeriod,_,_,Question.timing,Reply.timing,
       casesFor (access "6459.5"),fun x => congrArg (Option.map Reply.timing) (resolve_by_cases (access "6459.5") x)⟩
  | .excusablePenalty =>
     ⟨"CA:6592@RTC6592.20224744",.excusablePenalty,_,_,Question.timing,Reply.timing,
       casesFor (access "6592"),fun x => congrArg (Option.map Reply.timing) (resolve_by_cases (access "6592") x)⟩
  | .excusableInterest =>
     ⟨"CA:6593@RTC6593.20224745",.excusableInterest,_,_,Question.timing,Reply.timing,
       casesFor (access "6593"),fun x => congrArg (Option.map Reply.timing) (resolve_by_cases (access "6593") x)⟩
  | .agencyError =>
     ⟨"CA:6593.5@RTC6593.5.20224746",.agencyError,_,_,Question.timing,Reply.timing,
       casesFor (access "6593.5"),fun x => congrArg (Option.map Reply.timing) (resolve_by_cases (access "6593.5") x)⟩
  | .leaseInjunction =>
     ⟨"CA:6594@RTC6594.1981714403",.leaseInjunction,_,_,Question.timing,Reply.timing,
       casesFor (access "6594"),fun x => congrArg (Option.map Reply.timing) (resolve_by_cases (access "6594") x)⟩
  | .reliedWriting =>
     ⟨"CA:6596@RTC6596.19914021",.reliedWriting,_,_,Question.timing,Reply.timing,
       casesFor (access "6596"),fun x => congrArg (Option.map Reply.timing) (resolve_by_cases (access "6596") x)⟩
  | .localPeriods =>
     ⟨"CA:6470@RTC6470.196924",.localPeriods,_,_,Question.advance,Reply.advance,
       casesFor (requiredAdvance "6470"),fun x => congrArg (Option.map Reply.advance) (resolve_by_cases (requiredAdvance "6470") x)⟩
  | .advanceNotice =>
     ⟨"CA:6471@RTC6471.2000135151",.advanceNotice,_,_,Question.advance,Reply.advance,
       casesFor (requiredAdvance "6471"),fun x => congrArg (Option.map Reply.advance) (resolve_by_cases (requiredAdvance "6471") x)⟩
  | .fuelShare =>
     ⟨"CA:6471.4@RTC6471.4.20014291",.fuelShare,_,_,Question.advance,Reply.advance,
       casesFor (requiredAdvance "6471.4"),fun x => congrArg (Option.map Reply.advance) (resolve_by_cases (requiredAdvance "6471.4") x)⟩
  | .dealerShare =>
     ⟨"CA:6471.6@RTC6471.6.20244991",.dealerShare,_,_,Question.advance,Reply.advance,
       casesFor (requiredAdvance "6471.6"),fun x => congrArg (Option.map Reply.advance) (resolve_by_cases (requiredAdvance "6471.6") x)⟩
  | .advanceDay =>
     ⟨"CA:6472@RTC6472.2000135152",.advanceDay,_,_,Question.advance,Reply.advance,
       casesFor (requiredAdvance "6472"),fun x => congrArg (Option.map Reply.advance) (resolve_by_cases (requiredAdvance "6472") x)⟩
  | .creditQuarter =>
     ⟨"CA:6473@RTC6473.19665",.creditQuarter,_,_,Question.advance,Reply.advance,
       casesFor (requiredAdvance "6473"),fun x => congrArg (Option.map Reply.advance) (resolve_by_cases (requiredAdvance "6473") x)⟩
  | .basisRecords =>
     ⟨"CA:6474@RTC6474.1985106125",.basisRecords,_,_,Question.advance,Reply.advance,
       casesFor (requiredAdvance "6474"),fun x => congrArg (Option.map Reply.advance) (resolve_by_cases (requiredAdvance "6474") x)⟩
  | .advanceServed =>
     ⟨"CA:6479@RTC6479.1974610",.advanceServed,_,_,Question.advance,Reply.advance,
       casesFor (requiredAdvance "6479"),fun x => congrArg (Option.map Reply.advance) (resolve_by_cases (requiredAdvance "6479") x)⟩
  | .lateAdvance =>
     ⟨"CA:6476@RTC6476.19665",.lateAdvance,_,_,Question.late,Reply.late,
       casesFor (lateLaw "6476"),fun x => congrArg (Option.map Reply.late) (resolve_by_cases (lateLaw "6476") x)⟩
  | .missedAdvance =>
     ⟨"CA:6477@RTC6477.19994843",.missedAdvance,_,_,Question.late,Reply.late,
       casesFor (lateLaw "6477"),fun x => congrArg (Option.map Reply.late) (resolve_by_cases (lateLaw "6477") x)⟩
  | .negligentAdvance =>
     ⟨"CA:6478@RTC6478.20073422",.negligentAdvance,_,_,Question.late,Reply.late,
       casesFor (lateLaw "6478"),fun x => congrArg (Option.map Reply.late) (resolve_by_cases (lateLaw "6478") x)⟩
  | .cappedPenalty =>
     ⟨"CA:6591@RTC6591.1996108729",.cappedPenalty,_,_,Question.late,Reply.late,
       casesFor (lateLaw "6591"),fun x => congrArg (Option.map Reply.late) (resolve_by_cases (lateLaw "6591") x)⟩
  | .dailyRelief =>
     ⟨"CA:6591.6@RTC6591.6.202143214",.dailyRelief,_,_,Question.late,Reply.late,
       casesFor (lateLaw "6591.6"),fun x => congrArg (Option.map Reply.late) (resolve_by_cases (lateLaw "6591.6") x)⟩
  | .interestInstead =>
     ⟨"CA:6592.5@RTC6592.5.199311096",.interestInstead,_,_,Question.late,Reply.late,
       casesFor (lateLaw "6592.5"),fun x => congrArg (Option.map Reply.late) (resolve_by_cases (lateLaw "6592.5") x)⟩
  | .unremittedTax =>
     ⟨"CA:6597@RTC6597.202449913",.unremittedTax,_,_,Question.late,Reply.late,
       casesFor (lateLaw "6597"),fun x => congrArg (Option.map Reply.late) (resolve_by_cases (lateLaw "6597") x)⟩
  | .spousalRelief =>
     ⟨"CA:6456@RTC6456.200010521",.spousalRelief,_,_,Question.spouseClaim,Reply.spouseClaim,
       casesFor (remedyFor "6456"),fun x => congrArg (Option.map Reply.spouseClaim) (resolve_by_cases (remedyFor "6456") x)⟩
  | .eftPayment =>
     ⟨"CA:6479.3@RTC6479.3.20225613",.eftPayment,_,_,Question.electronic,Reply.electronic,
       casesFor (wireRule "6479.3"),fun x => congrArg (Option.map Reply.electronic) (resolve_by_cases (wireRule "6479.3") x)⟩
  | .signedTransmission =>
     ⟨"CA:6479.31@RTC6479.31.20009235",.signedTransmission,_,_,Question.electronic,Reply.electronic,
       casesFor (wireRule "6479.31"),fun x => congrArg (Option.map Reply.electronic) (resolve_by_cases (wireRule "6479.31") x)⟩
  | .wrongMethod =>
     ⟨"CA:6479.4@RTC6479.4.19914734",.wrongMethod,_,_,Question.electronic,Reply.electronic,
       casesFor (wireRule "6479.4"),fun x => congrArg (Option.map Reply.electronic) (resolve_by_cases (wireRule "6479.4") x)⟩
  | .wireMethod =>
     ⟨"CA:6479.5@RTC6479.5.19914734",.wireMethod,_,_,Question.electronic,Reply.electronic,
       casesFor (wireRule "6479.5"),fun x => congrArg (Option.map Reply.electronic) (resolve_by_cases (wireRule "6479.5") x)⟩
  | .wholesaleCapacity =>
     ⟨"CA:6480@RTC6480.20014292",.wholesaleCapacity,_,_,Question.fuelAccount,Reply.fuelAccount,
       casesFor (salesPrepaid "6480"),fun x => congrArg (Option.map Reply.fuelAccount) (resolve_by_cases (salesPrepaid "6480") x)⟩
  | .fuelDebt =>
     ⟨"CA:6480.1@RTC6480.1.20135232",.fuelDebt,_,_,Question.fuelAccount,Reply.fuelAccount,
       casesFor (salesPrepaid "6480.1"),fun x => congrArg (Option.map Reply.fuelAccount) (resolve_by_cases (salesPrepaid "6480.1") x)⟩
  | .fuelRecords =>
     ⟨"CA:6480.2@RTC6480.2.20014294",.fuelRecords,_,_,Question.fuelAccount,Reply.fuelAccount,
       casesFor (salesPrepaid "6480.2"),fun x => congrArg (Option.map Reply.fuelAccount) (resolve_by_cases (salesPrepaid "6480.2") x)⟩
  | .fuelDeadline =>
     ⟨"CA:6480.3@RTC6480.3.20014295",.fuelDeadline,_,_,Question.fuelAccount,Reply.fuelAccount,
       casesFor (salesPrepaid "6480.3"),fun x => congrArg (Option.map Reply.fuelAccount) (resolve_by_cases (salesPrepaid "6480.3") x)⟩
  | .fuelLate =>
     ⟨"CA:6480.4@RTC6480.4.20014296",.fuelLate,_,_,Question.fuelAccount,Reply.fuelAccount,
       casesFor (salesPrepaid "6480.4"),fun x => congrArg (Option.map Reply.fuelAccount) (resolve_by_cases (salesPrepaid "6480.4") x)⟩
  | .badAccount =>
     ⟨"CA:6480.6@RTC6480.6.20014298",.badAccount,_,_,Question.fuelAccount,Reply.fuelAccount,
       casesFor (salesPrepaid "6480.6"),fun x => congrArg (Option.map Reply.fuelAccount) (resolve_by_cases (salesPrepaid "6480.6") x)⟩
  | .farmPurchase =>
     ⟨"CA:6480.9@RTC6480.9.20045274",.farmPurchase,_,_,Question.fuelAccount,Reply.fuelAccount,
       casesFor (salesPrepaid "6480.9"),fun x => congrArg (Option.map Reply.fuelAccount) (resolve_by_cases (salesPrepaid "6480.9") x)⟩
  | .supplierGuarantee =>
     ⟨"CA:6480.7@RTC6480.7.20014299",.supplierGuarantee,_,_,Question.collateral,Reply.collateral,
       casesFor (bondLaw "6480.7"),fun x => congrArg (Option.map Reply.collateral) (resolve_by_cases (bondLaw "6480.7") x)⟩
  | .sellerGuarantee =>
     ⟨"CA:6701@RTC6701.202449914",.sellerGuarantee,_,_,Question.collateral,Reply.collateral,
       casesFor (bondLaw "6701"),fun x => congrArg (Option.map Reply.collateral) (resolve_by_cases (bondLaw "6701") x)⟩
  | .closingGuarantee =>
     ⟨"CA:6815@RTC6815.19665",.closingGuarantee,_,_,Question.collateral,Reply.collateral,
       casesFor (bondLaw "6815"),fun x => congrArg (Option.map Reply.collateral) (resolve_by_cases (bondLaw "6815") x)⟩
  | .authority =>
     ⟨"CA:6481@RTC6481.19849303",.authority,_,_,Question.assessment,Reply.assessment,
       casesFor (determineTax "6481"),fun x => congrArg (Option.map Reply.assessment) (resolve_by_cases (determineTax "6481") x)⟩
  | .careless =>
     ⟨"CA:6484@RTC6484.194136",.careless,_,_,Question.assessment,Reply.assessment,
       casesFor (determineTax "6484"),fun x => congrArg (Option.map Reply.assessment) (resolve_by_cases (determineTax "6484") x)⟩
  | .fraud =>
     ⟨"CA:6485@RTC6485.194136",.fraud,_,_,Question.assessment,Reply.assessment,
       casesFor (determineTax "6485"),fun x => congrArg (Option.map Reply.assessment) (resolve_by_cases (determineTax "6485") x)⟩
  | .foreignPlate =>
     ⟨"CA:6485.1@RTC6485.1.198414906",.foreignPlate,_,_,Question.assessment,Reply.assessment,
       casesFor (determineTax "6485.1"),fun x => congrArg (Option.map Reply.assessment) (resolve_by_cases (determineTax "6485.1") x)⟩
  | .noReport =>
     ⟨"CA:6511@RTC6511.19849304",.noReport,_,_,Question.assessment,Reply.assessment,
       casesFor (determineTax "6511"),fun x => congrArg (Option.map Reply.assessment) (resolve_by_cases (determineTax "6511") x)⟩
  | .noReportFraud =>
     ⟨"CA:6514@RTC6514.1941247",.noReportFraud,_,_,Question.assessment,Reply.assessment,
       casesFor (determineTax "6514"),fun x => congrArg (Option.map Reply.assessment) (resolve_by_cases (determineTax "6514") x)⟩
  | .noReportPlate =>
     ⟨"CA:6514.1@RTC6514.1.198414907",.noReportPlate,_,_,Question.assessment,Reply.assessment,
       casesFor (determineTax "6514.1"),fun x => congrArg (Option.map Reply.assessment) (resolve_by_cases (determineTax "6514.1") x)⟩
  | .immediate =>
     ⟨"CA:6536@RTC6536.19849306",.immediate,_,_,Question.assessment,Reply.assessment,
       casesFor (determineTax "6536"),fun x => congrArg (Option.map Reply.assessment) (resolve_by_cases (determineTax "6536") x)⟩
  | .assessInterest =>
     ⟨"CA:6482@RTC6482.198410203",.assessInterest,_,_,Question.account,Reply.account,
       casesFor (determinationBalance "6482"),fun x => congrArg (Option.map Reply.account) (resolve_by_cases (determinationBalance "6482") x)⟩
  | .crossPeriod =>
     ⟨"CA:6483@RTC6483.194136",.crossPeriod,_,_,Question.account,Reply.account,
       casesFor (determinationBalance "6483"),fun x => congrArg (Option.map Reply.account) (resolve_by_cases (determinationBalance "6483") x)⟩
  | .noReportOffset =>
     ⟨"CA:6512@RTC6512.194136",.noReportOffset,_,_,Question.account,Reply.account,
       casesFor (determinationBalance "6512"),fun x => congrArg (Option.map Reply.account) (resolve_by_cases (determinationBalance "6512") x)⟩
  | .noReportInterest =>
     ⟨"CA:6513@RTC6513.198410204",.noReportInterest,_,_,Question.account,Reply.account,
       casesFor (determinationBalance "6513"),fun x => congrArg (Option.map Reply.account) (resolve_by_cases (determinationBalance "6513") x)⟩
  | .yearsNotice =>
     ⟨"CA:6487@RTC6487.20244993",.yearsNotice,_,_,Question.limitation,Reply.limitation,
       casesFor (noticeWindow "6487"),fun x => congrArg (Option.map Reply.limitation) (resolve_by_cases (noticeWindow "6487") x)⟩
  | .outRetailer =>
     ⟨"CA:6487.05@RTC6487.05.20244994",.outRetailer,_,_,Question.limitation,Reply.limitation,
       casesFor (noticeWindow "6487.05"),fun x => congrArg (Option.map Reply.limitation) (resolve_by_cases (noticeWindow "6487.05") x)⟩
  | .localBuyer =>
     ⟨"CA:6487.06@RTC6487.06.20244995",.localBuyer,_,_,Question.limitation,Reply.limitation,
       casesFor (noticeWindow "6487.06"),fun x => congrArg (Option.map Reply.limitation) (resolve_by_cases (noticeWindow "6487.06") x)⟩
  | .stored2019 =>
     ⟨"CA:6487.07@RTC6487.07.2019349",.stored2019,_,_,Question.limitation,Reply.limitation,
       casesFor (noticeWindow "6487.07"),fun x => congrArg (Option.map Reply.limitation) (resolve_by_cases (noticeWindow "6487.07") x)⟩
  | .estateDemand =>
     ⟨"CA:6487.1@RTC6487.1.20244996",.estateDemand,_,_,Question.limitation,Reply.limitation,
       casesFor (noticeWindow "6487.1"),fun x => congrArg (Option.map Reply.limitation) (resolve_by_cases (noticeWindow "6487.1") x)⟩
  | .oldPartner =>
     ⟨"CA:6487.2@RTC6487.2.20244997",.oldPartner,_,_,Question.limitation,Reply.limitation,
       casesFor (noticeWindow "6487.2"),fun x => congrArg (Option.map Reply.limitation) (resolve_by_cases (noticeWindow "6487.2") x)⟩
  | .spousalLimit =>
     ⟨"CA:6487.3@RTC6487.3.20244998",.spousalLimit,_,_,Question.limitation,Reply.limitation,
       casesFor (noticeWindow "6487.3"),fun x => congrArg (Option.map Reply.limitation) (resolve_by_cases (noticeWindow "6487.3") x)⟩
  | .writtenConsent =>
     ⟨"CA:6488@RTC6488.20244999",.writtenConsent,_,_,Question.limitation,Reply.limitation,
       casesFor (noticeWindow "6488"),fun x => congrArg (Option.map Reply.limitation) (resolve_by_cases (noticeWindow "6488") x)⟩
  | .properDelivery =>
     ⟨"CA:6486@RTC6486.20244992",.properDelivery,_,_,Question.notice,Reply.notice,
       casesFor (serviceLaw "6486"),fun x => congrArg (Option.map Reply.notice) (resolve_by_cases (serviceLaw "6486") x)⟩
  | .noticeEstimate =>
     ⟨"CA:6515@RTC6515.202449910",.noticeEstimate,_,_,Question.notice,Reply.notice,
       casesFor (serviceLaw "6515"),fun x => congrArg (Option.map Reply.notice) (resolve_by_cases (serviceLaw "6515") x)⟩
  | .noticeJeopardy =>
     ⟨"CA:6539@RTC6539.202449911",.noticeJeopardy,_,_,Question.notice,Reply.notice,
       casesFor (serviceLaw "6539"),fun x => congrArg (Option.map Reply.notice) (resolve_by_cases (serviceLaw "6539") x)⟩
  | .noticeDecision =>
     ⟨"CA:6566@RTC6566.202449912",.noticeDecision,_,_,Question.notice,Reply.notice,
       casesFor (serviceLaw "6566"),fun x => congrArg (Option.map Reply.notice) (resolve_by_cases (serviceLaw "6566") x)⟩
  | .thirtyDays =>
     ⟨"CA:6561@RTC6561.1982454149",.thirtyDays,_,_,Question.ordinaryAppeal,Reply.ordinaryAppeal,
       casesFor (redetermine "6561"),fun x => congrArg (Option.map Reply.ordinaryAppeal) (resolve_by_cases (redetermine "6561") x)⟩
  | .reconsideration =>
     ⟨"CA:6562@RTC6562.194136",.reconsideration,_,_,Question.ordinaryAppeal,Reply.ordinaryAppeal,
       casesFor (redetermine "6562"),fun x => congrArg (Option.map Reply.ordinaryAppeal) (resolve_by_cases (redetermine "6562") x)⟩
  | .orderFinal =>
     ⟨"CA:6564@RTC6564.194136",.orderFinal,_,_,Question.ordinaryAppeal,Reply.ordinaryAppeal,
       casesFor (redetermine "6564"),fun x => congrArg (Option.map Reply.ordinaryAppeal) (resolve_by_cases (redetermine "6564") x)⟩
  | .finalDebt =>
     ⟨"CA:6565@RTC6565.194136",.finalDebt,_,_,Question.ordinaryAppeal,Reply.ordinaryAppeal,
       casesFor (redetermine "6565"),fun x => congrArg (Option.map Reply.ordinaryAppeal) (resolve_by_cases (redetermine "6565") x)⟩
  | .claimIncrease =>
     ⟨"CA:6563@RTC6563.198417281",.claimIncrease,_,_,Question.change,Reply.change,
       casesFor (amountReview "6563"),fun x => congrArg (Option.map Reply.change) (resolve_by_cases (amountReview "6563") x)⟩
  | .jeopardyFinal =>
     ⟨"CA:6537@RTC6537.194136",.jeopardyFinal,_,_,Question.jeopardy,Reply.jeopardy,
       casesFor (urgentLaw "6537"),fun x => congrArg (Option.map Reply.jeopardy) (resolve_by_cases (urgentLaw "6537") x)⟩
  | .securityPetition =>
     ⟨"CA:6538@RTC6538.194136",.securityPetition,_,_,Question.jeopardy,Reply.jeopardy,
       casesFor (urgentLaw "6538"),fun x => congrArg (Option.map Reply.jeopardy) (resolve_by_cases (urgentLaw "6538") x)⟩
  | .administrativeReview =>
     ⟨"CA:6538.5@RTC6538.5.1977329",.administrativeReview,_,_,Question.jeopardy,Reply.jeopardy,
       casesFor (urgentLaw "6538.5"),fun x => congrArg (Option.map Reply.jeopardy) (resolve_by_cases (urgentLaw "6538.5") x)⟩
  | .depositFrozen =>
     ⟨"CA:6702@RTC6702.19845621",.depositFrozen,_,_,Question.holding,Reply.holding,
       casesFor (holdAmounts "6702"),fun x => congrArg (Option.map Reply.holding) (resolve_by_cases (holdAmounts "6702") x)⟩
  | .recurringLevy =>
     ⟨"CA:6703@RTC6703.20224747",.recurringLevy,_,_,Question.holding,Reply.holding,
       casesFor (holdAmounts "6703"),fun x => congrArg (Option.map Reply.holding) (resolve_by_cases (holdAmounts "6703") x)⟩
  | .employerLiable =>
     ⟨"CA:6704@RTC6704.200010523",.employerLiable,_,_,Question.holding,Reply.holding,
       casesFor (holdAmounts "6704"),fun x => congrArg (Option.map Reply.holding) (resolve_by_cases (holdAmounts "6704") x)⟩
  | .sueToCollect =>
     ⟨"CA:6711@RTC6711.198060015",.sueToCollect,_,_,Question.lawsuit,Reply.lawsuit,
       casesFor (collectionProceeding "6711"),fun x => congrArg (Option.map Reply.lawsuit) (resolve_by_cases (collectionProceeding "6711") x)⟩
  | .attorneyGeneral =>
     ⟨"CA:6712@RTC6712.194136",.attorneyGeneral,_,_,Question.lawsuit,Reply.lawsuit,
       casesFor (collectionProceeding "6712"),fun x => congrArg (Option.map Reply.lawsuit) (resolve_by_cases (collectionProceeding "6712") x)⟩
  | .attachment =>
     ⟨"CA:6713@RTC6713.19741516",.attachment,_,_,Question.lawsuit,Reply.lawsuit,
       casesFor (collectionProceeding "6713"),fun x => congrArg (Option.map Reply.lawsuit) (resolve_by_cases (collectionProceeding "6713") x)⟩
  | .presumptive =>
     ⟨"CA:6714@RTC6714.194136",.presumptive,_,_,Question.lawsuit,Reply.lawsuit,
       casesFor (collectionProceeding "6714"),fun x => congrArg (Option.map Reply.lawsuit) (resolve_by_cases (collectionProceeding "6714") x)⟩
  | .serveRetailer =>
     ⟨"CA:6715@RTC6715.194136",.serveRetailer,_,_,Question.lawsuit,Reply.lawsuit,
       casesFor (collectionProceeding "6715"),fun x => congrArg (Option.map Reply.lawsuit) (resolve_by_cases (collectionProceeding "6715") x)⟩
  | .certificateDebt =>
     ⟨"CA:6736@RTC6736.200329642.5",.certificateDebt,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6736"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6736") x)⟩
  | .entryDebt =>
     ⟨"CA:6737@RTC6737.200329642.7",.entryDebt,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6737"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6737") x)⟩
  | .countyDebt =>
     ⟨"CA:6738@RTC6738.200329642.9",.countyDebt,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6738"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6738") x)⟩
  | .saleProcess =>
     ⟨"CA:6739@RTC6739.194136",.saleProcess,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6739"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6739") x)⟩
  | .lienRelease =>
     ⟨"CA:6740@RTC6740.198060015.5",.lienRelease,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6740"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6740") x)⟩
  | .personalServices =>
     ⟨"CA:6756@RTC6756.198060016",.personalServices,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6756"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6756") x)⟩
  | .lienDate =>
     ⟨"CA:6757@RTC6757.19949037",.lienDate,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6757"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6757") x)⟩
  | .issueWrit =>
     ⟨"CA:6776@RTC6776.1998931446",.issueWrit,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6776"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6776") x)⟩
  | .payCosts =>
     ⟨"CA:6777@RTC6777.1998931447",.payCosts,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6777"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6777") x)⟩
  | .collectCosts =>
     ⟨"CA:6778@RTC6778.194136",.collectCosts,_,_,Question.enforcement,Reply.enforcement,
       casesFor (enforcementRule "6778"),fun x => congrArg (Option.map Reply.enforcement) (resolve_by_cases (enforcementRule "6778") x)⟩
  | .takeAssets =>
     ⟨"CA:6796@RTC6796.1943889",.takeAssets,_,_,Question.assetSale,Reply.assetSale,
       casesFor (disposeAssets "6796"),fun x => congrArg (Option.map Reply.assetSale) (resolve_by_cases (disposeAssets "6796") x)⟩
  | .announceSale =>
     ⟨"CA:6797@RTC6797.199015284",.announceSale,_,_,Question.assetSale,Reply.assetSale,
       casesFor (disposeAssets "6797"),fun x => congrArg (Option.map Reply.assetSale) (resolve_by_cases (disposeAssets "6797") x)⟩
  | .auctionTitle =>
     ⟨"CA:6798@RTC6798.194136",.auctionTitle,_,_,Question.assetSale,Reply.assetSale,
       casesFor (disposeAssets "6798"),fun x => congrArg (Option.map Reply.assetSale) (resolve_by_cases (disposeAssets "6798") x)⟩
  | .auctionRemainder =>
     ⟨"CA:6799@RTC6799.199686014",.auctionRemainder,_,_,Question.assetSale,Reply.assetSale,
       casesFor (disposeAssets "6799"),fun x => congrArg (Option.map Reply.assetSale) (resolve_by_cases (disposeAssets "6799") x)⟩
  | .stockPurchased =>
     ⟨"CA:6811@RTC6811.1963613",.stockPurchased,_,_,Question.owners,Reply.owners,
       casesFor (holdBusiness "6811"),fun x => congrArg (Option.map Reply.owners) (resolve_by_cases (holdBusiness "6811") x)⟩
  | .buyerDebt =>
     ⟨"CA:6812@RTC6812.19912367",.buyerDebt,_,_,Question.owners,Reply.owners,
       casesFor (holdBusiness "6812"),fun x => congrArg (Option.map Reply.owners) (resolve_by_cases (holdBusiness "6812") x)⟩
  | .secureDebt =>
     ⟨"CA:6813@RTC6813.1978827",.secureDebt,_,_,Question.owners,Reply.owners,
       casesFor (holdBusiness "6813"),fun x => congrArg (Option.map Reply.owners) (resolve_by_cases (holdBusiness "6813") x)⟩
  | .enforceBuyer =>
     ⟨"CA:6814@RTC6814.19897684",.enforceBuyer,_,_,Question.owners,Reply.owners,
       casesFor (holdBusiness "6814"),fun x => congrArg (Option.map Reply.owners) (resolve_by_cases (holdBusiness "6814") x)⟩
  | .companyOfficer =>
     ⟨"CA:6829@RTC6829.202449915",.companyOfficer,_,_,Question.owners,Reply.owners,
       casesFor (holdBusiness "6829"),fun x => congrArg (Option.map Reply.owners) (resolve_by_cases (holdBusiness "6829") x)⟩
  | .newCompanyUse =>
     ⟨"CA:6829.5@RTC6829.5.202610363",.newCompanyUse,_,_,Question.owners,Reply.owners,
       casesFor (holdBusiness "6829.5"),fun x => congrArg (Option.map Reply.owners) (resolve_by_cases (holdBusiness "6829.5") x)⟩
  | .planTerms =>
     ⟨"CA:6832@RTC6832.200010523.5",.planTerms,_,_,Question.agreement,Reply.agreement,
       casesFor (planDuty "6832"),fun x => congrArg (Option.map Reply.agreement) (resolve_by_cases (planDuty "6832") x)⟩
  | .planStatement =>
     ⟨"CA:6832.5@RTC6832.5.19999291.5",.planStatement,_,_,Question.agreement,Reply.agreement,
       casesFor (planDuty "6832.5"),fun x => congrArg (Option.map Reply.agreement) (resolve_by_cases (planDuty "6832.5") x)⟩
  | .planNotice =>
     ⟨"CA:6832.6@RTC6832.6.200010524",.planNotice,_,_,Question.agreement,Reply.agreement,
       casesFor (planDuty "6832.6"),fun x => congrArg (Option.map Reply.agreement) (resolve_by_cases (planDuty "6832.6") x)⟩
  | .controllerRecords =>
     ⟨"CA:6826@RTC6826.194136",.controllerRecords,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6826"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6826") x)⟩
  | .multipleRemedies =>
     ⟨"CA:6827@RTC6827.194136",.multipleRemedies,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6827"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6827") x)⟩
  | .actForPeople =>
     ⟨"CA:6828@RTC6828.194136",.actForPeople,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6828"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6828") x)⟩
  | .privateCollection =>
     ⟨"CA:6830@RTC6830.199555510",.privateCollection,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6830"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6830") x)⟩
  | .assetsUnderFirm =>
     ⟨"CA:6831@RTC6831.199610034.5",.assetsUnderFirm,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6831"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6831") x)⟩
  | .recoveryFee =>
     ⟨"CA:6833@RTC6833.202143215",.recoveryFee,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6833"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6833") x)⟩
  | .sendPayrollOrder =>
     ⟨"CA:6834@RTC6834.20235112",.sendPayrollOrder,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6834"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6834") x)⟩
  | .delegation =>
     ⟨"CA:6835@RTC6835.20114556",.delegation,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6835"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6835") x)⟩
  | .collectOtherDebt =>
     ⟨"CA:6850@RTC6850.20114557",.collectOtherDebt,_,_,Question.authorization,Reply.authorization,
       casesFor (collectionScope "6850"),fun x => congrArg (Option.map Reply.authorization) (resolve_by_cases (collectionScope "6850") x)⟩
  | .usRefund =>
     ⟨"US:6511",.usRefund,_,_,Question.tolling,Reply.tolling,
       casesFor (disabilityTime "US:6511"),fun x => congrArg (Option.map Reply.tolling) (resolve_by_cases (disabilityTime "US:6511") x)⟩
  | .stateRefund =>
     ⟨"CA:19316@RTC19316.200280715",.stateRefund,_,_,Question.tolling,Reply.tolling,
       casesFor (disabilityTime "19316"),fun x => congrArg (Option.map Reply.tolling) (resolve_by_cases (disabilityTime "19316") x)⟩
  | .salesRefund =>
     ⟨"CA:6902.4@RTC6902.4.19999291.7",.salesRefund,_,_,Question.tolling,Reply.tolling,
       casesFor (disabilityTime "6902.4"),fun x => congrArg (Option.map Reply.tolling) (resolve_by_cases (disabilityTime "6902.4") x)⟩
  | .deemedPaid =>
     ⟨"US:6513",.deemedPaid,_,_,Question.incomeClock,Reply.incomeClock,
       casesFor (claimDates "US:6513"),fun x => congrArg (Option.map Reply.incomeClock) (resolve_by_cases (claimDates "US:6513") x)⟩
  | .stateEstimate =>
     ⟨"CA:19363@RTC19363.200086234",.stateEstimate,_,_,Question.incomeClock,Reply.incomeClock,
       casesFor (claimDates "19363"),fun x => congrArg (Option.map Reply.incomeClock) (resolve_by_cases (claimDates "19363") x)⟩
  | .fourYearClaim =>
     ⟨"CA:19306@RTC19306.200154312",.fourYearClaim,_,_,Question.incomeClock,Reply.incomeClock,
       casesFor (claimDates "19306"),fun x => congrArg (Option.map Reply.incomeClock) (resolve_by_cases (claimDates "19306") x)⟩
  | .federalOffset =>
     ⟨"US:6402",.federalOffset,_,_,Question.certification,Reply.certification,
       casesFor (stateCertification "US:6402"),fun x => congrArg (Option.map Reply.certification) (resolve_by_cases (stateCertification "US:6402") x)⟩
  | .stateOffset =>
     ⟨"CA:19301@RTC19301.199760535",.stateOffset,_,_,Question.ftbRepayment,Reply.ftbRepayment,
       casesFor (stateRepayment "19301"),fun x => congrArg (Option.map Reply.ftbRepayment) (resolve_by_cases (stateRepayment "19301") x)⟩
  | .notOwed =>
     ⟨"CA:19302@RTC19302.199472635",.notOwed,_,_,Question.ftbRepayment,Reply.ftbRepayment,
       casesFor (stateRepayment "19302"),fun x => congrArg (Option.map Reply.ftbRepayment) (resolve_by_cases (stateRepayment "19302") x)⟩
  | .excessOverpaid =>
     ⟨"US:6401",.excessOverpaid,_,_,Question.federalEntitlement,Reply.federalEntitlement,
       casesFor (refundEntitlement "US:6401"),fun x => congrArg (Option.map Reply.federalEntitlement) (resolve_by_cases (refundEntitlement "US:6401") x)⟩
  | .installmentsExcess =>
     ⟨"US:6403",.installmentsExcess,_,_,Question.federalEntitlement,Reply.federalEntitlement,
       casesFor (refundEntitlement "US:6403"),fun x => congrArg (Option.map Reply.federalEntitlement) (resolve_by_cases (refundEntitlement "US:6403") x)⟩
  | .reviewBar =>
     ⟨"US:6406",.reviewBar,_,_,Question.federalEntitlement,Reply.federalEntitlement,
       casesFor (refundEntitlement "US:6406"),fun x => congrArg (Option.map Reply.federalEntitlement) (resolve_by_cases (refundEntitlement "US:6406") x)⟩
  | .schedulingDay =>
     ⟨"US:6407",.schedulingDay,_,_,Question.federalEntitlement,Reply.federalEntitlement,
       casesFor (refundEntitlement "US:6407"),fun x => congrArg (Option.map Reply.federalEntitlement) (resolve_by_cases (refundEntitlement "US:6407") x)⟩
  | .estateRefund =>
     ⟨"US:6408",.estateRefund,_,_,Question.federalEntitlement,Reply.federalEntitlement,
       casesFor (refundEntitlement "US:6408"),fun x => congrArg (Option.map Reply.federalEntitlement) (resolve_by_cases (refundEntitlement "US:6408") x)⟩
  | .benefitsExclusion =>
     ⟨"US:6409",.benefitsExclusion,_,_,Question.federalEntitlement,Reply.federalEntitlement,
       casesFor (refundEntitlement "US:6409"),fun x => congrArg (Option.map Reply.federalEntitlement) (resolve_by_cases (refundEntitlement "US:6409") x)⟩
  | .jointCommittee =>
     ⟨"US:6405",.jointCommittee,_,_,Question.committeeRefund,Reply.committeeRefund,
       casesFor (scheduleRefund "US:6405"),fun x => congrArg (Option.map Reply.committeeRefund) (resolve_by_cases (scheduleRefund "US:6405") x)⟩
  | .carryDeadline =>
     ⟨"US:6411",.carryDeadline,_,_,Question.carryRefund,Reply.carryRefund,
       casesFor (carryProcedure "US:6411"),fun x => congrArg (Option.map Reply.carryRefund) (resolve_by_cases (carryProcedure "US:6411") x)⟩
  | .irsErroneousReply =>
     ⟨"US:6404",.irsErroneousReply,_,_,Question.writtenRelief,Reply.writtenRelief,
       casesFor (relianceRelief "US:6404"),fun x => congrArg (Option.map Reply.writtenRelief) (resolve_by_cases (relianceRelief "US:6404") x)⟩
  | .ftbOpinion =>
     ⟨"CA:21012@RTC21012.198815732",.ftbOpinion,_,_,Question.writtenRelief,Reply.writtenRelief,
       casesFor (relianceRelief "21012"),fun x => congrArg (Option.map Reply.writtenRelief) (resolve_by_cases (relianceRelief "21012") x)⟩
  | .impliedRequest =>
     ⟨"CA:19307@RTC19307.19933126",.impliedRequest,_,_,Question.stateClaimLate,Reply.stateClaimLate,
       casesFor (ftbClaimRule "19307"),fun x => congrArg (Option.map Reply.stateClaimLate) (resolve_by_cases (ftbClaimRule "19307") x)⟩
  | .signedExtension =>
     ⟨"CA:19308@RTC19308.19933126",.signedExtension,_,_,Question.stateClaimLate,Reply.stateClaimLate,
       casesFor (ftbClaimRule "19308"),fun x => congrArg (Option.map Reply.stateClaimLate) (resolve_by_cases (ftbClaimRule "19308") x)⟩
  | .unsignedExtension =>
     ⟨"CA:19309@RTC19309.19933126",.unsignedExtension,_,_,Question.stateClaimLate,Reply.stateClaimLate,
       casesFor (ftbClaimRule "19309"),fun x => congrArg (Option.map Reply.stateClaimLate) (resolve_by_cases (ftbClaimRule "19309") x)⟩
  | .lateStateCredit =>
     ⟨"CA:19311.5@RTC19311.5.20083056",.lateStateCredit,_,_,Question.stateClaimLate,Reply.stateClaimLate,
       casesFor (ftbClaimRule "19311.5"),fun x => congrArg (Option.map Reply.stateClaimLate) (resolve_by_cases (ftbClaimRule "19311.5") x)⟩
  | .ftbAgreement =>
     ⟨"CA:19377.5@RTC19377.5.201145513",.ftbAgreement,_,_,Question.stateClaimLate,Reply.stateClaimLate,
       casesFor (ftbClaimRule "19377.5"),fun x => congrArg (Option.map Reply.stateClaimLate) (resolve_by_cases (ftbClaimRule "19377.5") x)⟩
  | .statutorySalesClaim =>
     ⟨"CA:6902@RTC6902.19929026",.statutorySalesClaim,_,_,Question.sellerClocks,Reply.sellerClocks,
       casesFor (timingOrder "6902"),fun x => congrArg (Option.map Reply.sellerClocks) (resolve_by_cases (timingOrder "6902") x)⟩
  | .enforcedSalesClaim =>
     ⟨"CA:6902.3@RTC6902.3.2006538617",.enforcedSalesClaim,_,_,Question.sellerClocks,Reply.sellerClocks,
       casesFor (timingOrder "6902.3"),fun x => congrArg (Option.map Reply.sellerClocks) (resolve_by_cases (timingOrder "6902.3") x)⟩
  | .certifyExcess =>
     ⟨"CA:6901@RTC6901.20224748",.certifyExcess,_,_,Question.salesRefundDirection,Reply.salesRefundDirection,
       casesFor (recipientRule "6901"),fun x => congrArg (Option.map Reply.salesRefundDirection) (resolve_by_cases (recipientRule "6901") x)⟩
  | .customerExcess =>
     ⟨"CA:6901.5@RTC6901.5.1987384",.customerExcess,_,_,Question.salesRefundDirection,Reply.salesRefundDirection,
       casesFor (recipientRule "6901.5"),fun x => congrArg (Option.map Reply.salesRefundDirection) (resolve_by_cases (recipientRule "6901.5") x)⟩
  | .mobileHomeOverpayment =>
     ⟨"CA:6902.1@RTC6902.1.19817811",.mobileHomeOverpayment,_,_,Question.salesRefundDirection,Reply.salesRefundDirection,
       casesFor (recipientRule "6902.1"),fun x => congrArg (Option.map Reply.salesRefundDirection) (resolve_by_cases (recipientRule "6902.1") x)⟩
  | .vendorProof =>
     ⟨"CA:6903@RTC6903.19897685",.vendorProof,_,_,Question.salesRefundDirection,Reply.salesRefundDirection,
       casesFor (recipientRule "6903"),fun x => congrArg (Option.map Reply.salesRefundDirection) (resolve_by_cases (recipientRule "6903") x)⟩
  | .illegalAmount =>
     ⟨"CA:6981@RTC6981.20224749",.illegalAmount,_,_,Question.salesRefundDirection,Reply.salesRefundDirection,
       casesFor (recipientRule "6981"),fun x => congrArg (Option.map Reply.salesRefundDirection) (resolve_by_cases (recipientRule "6981") x)⟩
  | .refundMonthly =>
     ⟨"CA:6907@RTC6907.19912367.4",.refundMonthly,_,_,Question.returnedSalesInterest,Reply.returnedSalesInterest,
       casesFor (interestOnSales "6907"),fun x => congrArg (Option.map Reply.returnedSalesInterest) (resolve_by_cases (interestOnSales "6907") x)⟩
  | .carelessness =>
     ⟨"CA:6908@RTC6908.1968540",.carelessness,_,_,Question.returnedSalesInterest,Reply.returnedSalesInterest,
       casesFor (interestOnSales "6908"),fun x => congrArg (Option.map Reply.returnedSalesInterest) (resolve_by_cases (interestOnSales "6908") x)⟩
  | .laterPayments =>
     ⟨"CA:6902.6@RTC6902.6.2016981",.laterPayments,_,_,Question.sellerPreservation,Reply.sellerPreservation,
       casesFor (salesPreservation "6902.6"),fun x => congrArg (Option.map Reply.sellerPreservation) (resolve_by_cases (salesPreservation "6902.6") x)⟩
  | .claimWaived =>
     ⟨"CA:6905@RTC6905.194136",.claimWaived,_,_,Question.sellerPreservation,Reply.sellerPreservation,
       casesFor (salesPreservation "6905"),fun x => congrArg (Option.map Reply.sellerPreservation) (resolve_by_cases (salesPreservation "6905") x)⟩
  | .denialNotice =>
     ⟨"CA:6906@RTC6906.194136",.denialNotice,_,_,Question.sellerPreservation,Reply.sellerPreservation,
       casesFor (salesPreservation "6906"),fun x => congrArg (Option.map Reply.sellerPreservation) (resolve_by_cases (salesPreservation "6906") x)⟩
  | .inLieuRefund =>
     ⟨"CA:6902.2@RTC6902.2.20036061",.inLieuRefund,_,_,Question.agencyRecovery,Reply.agencyRecovery,
       casesFor (salesRecoveryRule "6902.2"),fun x => congrArg (Option.map Reply.agencyRecovery) (resolve_by_cases (salesRecoveryRule "6902.2") x)⟩
  | .smogFund =>
     ⟨"CA:6909@RTC6909.2000325",.smogFund,_,_,Question.agencyRecovery,Reply.agencyRecovery,
       casesFor (salesRecoveryRule "6909"),fun x => congrArg (Option.map Reply.agencyRecovery) (resolve_by_cases (salesRecoveryRule "6909") x)⟩
  | .undoErroneous =>
     ⟨"CA:6961@RTC6961.19949038",.undoErroneous,_,_,Question.agencyRecovery,Reply.agencyRecovery,
       casesFor (salesRecoveryRule "6961"),fun x => congrArg (Option.map Reply.agencyRecovery) (resolve_by_cases (salesRecoveryRule "6961") x)⟩
  | .countyForum =>
     ⟨"CA:6962@RTC6962.194136",.countyForum,_,_,Question.agencyRecovery,Reply.agencyRecovery,
       casesFor (salesRecoveryRule "6962"),fun x => congrArg (Option.map Reply.agencyRecovery) (resolve_by_cases (salesRecoveryRule "6962") x)⟩
  | .prosecuteError =>
     ⟨"CA:6963@RTC6963.194136",.prosecuteError,_,_,Question.agencyRecovery,Reply.agencyRecovery,
       casesFor (salesRecoveryRule "6963"),fun x => congrArg (Option.map Reply.agencyRecovery) (resolve_by_cases (salesRecoveryRule "6963") x)⟩
  | .causedError =>
     ⟨"CA:6964@RTC6964.202449916",.causedError,_,_,Question.agencyRecovery,Reply.agencyRecovery,
       casesFor (salesRecoveryRule "6964"),fun x => congrArg (Option.map Reply.agencyRecovery) (resolve_by_cases (salesRecoveryRule "6964") x)⟩
  | .payByPermit =>
     ⟨"CA:7051.1@RTC7051.1.198513433",.payByPermit,_,_,Question.sellerDirect,Reply.sellerDirect,
       casesFor (payForSeller "7051.1"),fun x => congrArg (Option.map Reply.sellerDirect) (resolve_by_cases (payForSeller "7051.1") x)⟩
  | .wrongAllocation =>
     ⟨"CA:7051.2@RTC7051.2.198513434",.wrongAllocation,_,_,Question.sellerDirect,Reply.sellerDirect,
       casesFor (payForSeller "7051.2"),fun x => congrArg (Option.map Reply.sellerDirect) (resolve_by_cases (payForSeller "7051.2") x)⟩
  | .selfAssessEarlier =>
     ⟨"CA:7051.3@RTC7051.3.1998151",.selfAssessEarlier,_,_,Question.sellerDirect,Reply.sellerDirect,
       casesFor (payForSeller "prior7051.3"),fun x => congrArg (Option.map Reply.sellerDirect) (resolve_by_cases (payForSeller "prior7051.3") x)⟩
  | .selfAssessDigital =>
     ⟨"CA:7051.3@RTC7051.3.20262319",.selfAssessDigital,_,_,Question.sellerDirect,Reply.sellerDirect,
       casesFor (payForSeller "amended7051.3"),fun x => congrArg (Option.map Reply.sellerDirect) (resolve_by_cases (payForSeller "amended7051.3") x)⟩
  | .enforcePart =>
     ⟨"CA:7051@RTC7051.194136",.enforcePart,_,_,Question.agencyRules,Reply.agencyRules,
       casesFor (boardPowers "7051"),fun x => congrArg (Option.map Reply.agencyRules) (resolve_by_cases (boardPowers "7051") x)⟩
  | .retailGrocery =>
     ⟨"CA:7051.5@RTC7051.5.19721351",.retailGrocery,_,_,Question.agencyRules,Reply.agencyRules,
       casesFor (boardPowers "7051.5"),fun x => congrArg (Option.map Reply.agencyRules) (resolve_by_cases (boardPowers "7051.5") x)⟩
  | .appointOfficers =>
     ⟨"CA:7052@RTC7052.194136",.appointOfficers,_,_,Question.agencyRules,Reply.agencyRules,
       casesFor (boardPowers "7052"),fun x => congrArg (Option.map Reply.agencyRules) (resolve_by_cases (boardPowers "7052") x)⟩
  | .keepBooks =>
     ⟨"CA:7053@RTC7053.194136",.keepBooks,_,_,Question.agencyRules,Reply.agencyRules,
       casesFor (boardPowers "7053"),fun x => congrArg (Option.map Reply.agencyRules) (resolve_by_cases (boardPowers "7053") x)⟩
  | .examineBooks =>
     ⟨"CA:7054@RTC7054.194136",.examineBooks,_,_,Question.agencyRules,Reply.agencyRules,
       casesFor (boardPowers "7054"),fun x => congrArg (Option.map Reply.agencyRules) (resolve_by_cases (boardPowers "7054") x)⟩
  | .custodianReport =>
     ⟨"CA:7055@RTC7055.194136",.custodianReport,_,_,Question.agencyRules,Reply.agencyRules,
       casesFor (boardPowers "7055"),fun x => congrArg (Option.map Reply.agencyRules) (resolve_by_cases (boardPowers "7055") x)⟩
  | .mailingCertificate =>
     ⟨"CA:7058@RTC7058.1974610",.mailingCertificate,_,_,Question.agencyRules,Reply.agencyRules,
       casesFor (boardPowers "7058"),fun x => congrArg (Option.map Reply.agencyRules) (resolve_by_cases (boardPowers "7058") x)⟩
  | .salesIncentive =>
     ⟨"CA:7060@RTC7060.19926711",.salesIncentive,_,_,Question.agencyRules,Reply.agencyRules,
       casesFor (boardPowers "7060"),fun x => congrArg (Option.map Reply.agencyRules) (resolve_by_cases (boardPowers "7060") x)⟩
  | .inspectLocal =>
     ⟨"CA:7056@RTC7056.19977022",.inspectLocal,_,_,Question.confidentiality,Reply.confidentiality,
       casesFor (accessToRecords "7056"),fun x => congrArg (Option.map Reply.confidentiality) (resolve_by_cases (accessToRecords "7056") x)⟩
  | .recordsMisuse =>
     ⟨"CA:7056.5@RTC7056.5.19986232",.recordsMisuse,_,_,Question.confidentiality,Reply.confidentiality,
       casesFor (accessToRecords "7056.5"),fun x => congrArg (Option.map Reply.confidentiality) (resolve_by_cases (accessToRecords "7056.5") x)⟩
  | .preparerSecrecy =>
     ⟨"CA:7056.6@RTC7056.6.200010525",.preparerSecrecy,_,_,Question.confidentiality,Reply.confidentiality,
       casesFor (accessToRecords "7056.6"),fun x => congrArg (Option.map Reply.confidentiality) (resolve_by_cases (accessToRecords "7056.6") x)⟩
  | .licenseAccess =>
     ⟨"CA:7057@RTC7057.20114558",.licenseAccess,_,_,Question.confidentiality,Reply.confidentiality,
       casesFor (accessToRecords "7057"),fun x => congrArg (Option.map Reply.confidentiality) (resolve_by_cases (accessToRecords "7057") x)⟩
  | .contractAccess =>
     ⟨"CA:7057.5@RTC7057.5.20114559",.contractAccess,_,_,Question.confidentiality,Reply.confidentiality,
       casesFor (accessToRecords "7057.5"),fun x => congrArg (Option.map Reply.confidentiality) (resolve_by_cases (accessToRecords "7057.5") x)⟩
  | .listedArrears =>
     ⟨"CA:7063@RTC7063.201145510",.listedArrears,_,_,Question.confidentiality,Reply.confidentiality,
       casesFor (accessToRecords "7063"),fun x => congrArg (Option.map Reply.confidentiality) (resolve_by_cases (accessToRecords "7063") x)⟩
  | .salesPardon =>
     ⟨"CA:7070@RTC7070.20042266",.salesPardon,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "7070"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "7070") x)⟩
  | .incomePardon =>
     ⟨"CA:19730@RTC19730.200422611",.incomePardon,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19730"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19730") x)⟩
  | .salesTerms =>
     ⟨"CA:7071@RTC7071.20042266",.salesTerms,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "7071"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "7071") x)⟩
  | .incomeTerms =>
     ⟨"CA:19731@RTC19731.200422611",.incomeTerms,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19731"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19731") x)⟩
  | .amnestySales =>
     ⟨"CA:7072@RTC7072.20042266",.amnestySales,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "7072"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "7072") x)⟩
  | .amnestyIncome =>
     ⟨"CA:19732@RTC19732.20053984",.amnestyIncome,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19732"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19732") x)⟩
  | .amendSalesClaim =>
     ⟨"CA:7073@RTC7073.20042266",.amendSalesClaim,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "7073"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "7073") x)⟩
  | .amendIncomeClaim =>
     ⟨"CA:19733@RTC19733.20053985",.amendIncomeClaim,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19733"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19733") x)⟩
  | .salesPastDue =>
     ⟨"CA:7074@RTC7074.20053982",.salesPastDue,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "7074"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "7074") x)⟩
  | .incomePastDue =>
     ⟨"CA:19777.5@RTC19777.5.20053988",.incomePastDue,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19777.5"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19777.5") x)⟩
  | .salesOldPlan =>
     ⟨"CA:7075@RTC7075.20042266",.salesOldPlan,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "7075"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "7075") x)⟩
  | .incomeOldPlan =>
     ⟨"CA:19738@RTC19738.20053987",.incomeOldPlan,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19738"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19738") x)⟩
  | .incomeNoInterest =>
     ⟨"CA:19734@RTC19734.200422611",.incomeNoInterest,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19734"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19734") x)⟩
  | .incomeForms =>
     ⟨"CA:19735@RTC19735.200422611",.incomeForms,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19735"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19735") x)⟩
  | .remissionForms =>
     ⟨"CA:7076@RTC7076.20042266",.remissionForms,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "amnesty7076"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "amnesty7076") x)⟩
  | .publicProgram =>
     ⟨"CA:7077@RTC7077.20042266",.publicProgram,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "7077"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "7077") x)⟩
  | .salesNotice =>
     ⟨"CA:7078@RTC7078.20042266",.salesNotice,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "7078"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "7078") x)⟩
  | .incomeNotice =>
     ⟨"CA:19736@RTC19736.200422611",.incomeNotice,_,_,Question.oldAmnesty,Reply.oldAmnesty,
       casesFor (salesOrIncomeAmnesty "19736"),fun x => congrArg (Option.map Reply.oldAmnesty) (resolve_by_cases (salesOrIncomeAmnesty "19736") x)⟩
  | .managedAssignment =>
     ⟨"CA:7076@RTC7076.2003871",.managedAssignment,_,_,Question.auditRelief,Reply.auditRelief,
       casesFor (managedAssessment "managed7076"),fun x => congrArg (Option.map Reply.auditRelief) (resolve_by_cases (managedAssessment "managed7076") x)⟩
  | .auditPrerequisites =>
     ⟨"CA:7076.1@RTC7076.1.2003871",.auditPrerequisites,_,_,Question.auditRelief,Reply.auditRelief,
       casesFor (managedAssessment "7076.1"),fun x => congrArg (Option.map Reply.auditRelief) (resolve_by_cases (managedAssessment "7076.1") x)⟩
  | .assignedReview =>
     ⟨"CA:7076.2@RTC7076.2.2003871",.assignedReview,_,_,Question.auditRelief,Reply.auditRelief,
       casesFor (managedAssessment "7076.2"),fun x => congrArg (Option.map Reply.auditRelief) (resolve_by_cases (managedAssessment "7076.2") x)⟩
  | .freeToInspect =>
     ⟨"CA:7076.3@RTC7076.3.2003871",.freeToInspect,_,_,Question.auditRelief,Reply.auditRelief,
       casesFor (managedAssessment "7076.3"),fun x => congrArg (Option.map Reply.auditRelief) (resolve_by_cases (managedAssessment "7076.3") x)⟩
  | .halfInterestAfterAudit =>
     ⟨"CA:7076.4@RTC7076.4.2003871",.halfInterestAfterAudit,_,_,Question.auditRelief,Reply.auditRelief,
       casesFor (managedAssessment "7076.4"),fun x => congrArg (Option.map Reply.auditRelief) (resolve_by_cases (managedAssessment "7076.4") x)⟩
  | .salesRightsTitle =>
     ⟨"CA:7080@RTC7080.198815741",.salesRightsTitle,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7080"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7080") x)⟩
  | .legislativeAim =>
     ⟨"CA:7081@RTC7081.20016702",.legislativeAim,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7081"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7081") x)⟩
  | .applicationOfBill =>
     ⟨"CA:7082@RTC7082.198815741",.applicationOfBill,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7082"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7082") x)⟩
  | .taxAdvocate =>
     ⟨"CA:7083@RTC7083.198815741",.taxAdvocate,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7083"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7083") x)⟩
  | .salesEducation =>
     ⟨"CA:7084@RTC7084.19986126",.salesEducation,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7084"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7084") x)⟩
  | .complianceReport =>
     ⟨"CA:7085@RTC7085.198815741",.complianceReport,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7085"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7085") x)⟩
  | .simpleExplanation =>
     ⟨"CA:7086@RTC7086.198815741",.simpleExplanation,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7086"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7086") x)⟩
  | .quotaBan =>
     ⟨"CA:7087@RTC7087.19914022",.quotaBan,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7087"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7087") x)⟩
  | .contactQuality =>
     ⟨"CA:7088@RTC7088.198815741",.contactQuality,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7088"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7088") x)⟩
  | .delayReview =>
     ⟨"CA:7089@RTC7089.198815741",.delayReview,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7089"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7089") x)⟩
  | .recordingNotice =>
     ⟨"CA:7090@RTC7090.198815741",.recordingNotice,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7090"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7090") x)⟩
  | .discipline =>
     ⟨"CA:7092@RTC7092.198815741",.discipline,_,_,Question.hearingRights,Reply.hearingRights,
       casesFor (rightsAtHearing "7092"),fun x => congrArg (Option.map Reply.hearingRights) (resolve_by_cases (rightsAtHearing "7092") x)⟩
  | .cdtfaLevy =>
     ⟨"CA:7094@RTC7094.20181811",.cdtfaLevy,_,_,Question.restoreLevy,Reply.restoreLevy,
       casesFor (levyRule "7094"),fun x => congrArg (Option.map Reply.restoreLevy) (resolve_by_cases (levyRule "7094") x)⟩
  | .returnedProperty =>
     ⟨"CA:7094.1@RTC7094.1.19986128",.returnedProperty,_,_,Question.restoreLevy,Reply.restoreLevy,
       casesFor (levyRule "7094.1"),fun x => congrArg (Option.map Reply.restoreLevy) (resolve_by_cases (levyRule "7094.1") x)⟩
  | .ftbLevy =>
     ⟨"CA:21016@RTC21016.199993135",.ftbLevy,_,_,Question.restoreLevy,Reply.restoreLevy,
       casesFor (levyRule "21016"),fun x => congrArg (Option.map Reply.restoreLevy) (resolve_by_cases (levyRule "21016") x)⟩
  | .salesExemptLevy =>
     ⟨"CA:7095@RTC7095.198815741",.salesExemptLevy,_,_,Question.restoreLevy,Reply.restoreLevy,
       casesFor (levyRule "7095"),fun x => congrArg (Option.map Reply.restoreLevy) (resolve_by_cases (levyRule "7095") x)⟩
  | .incomeExemptLevy =>
     ⟨"CA:21017@RTC21017.198815732",.incomeExemptLevy,_,_,Question.restoreLevy,Reply.restoreLevy,
       casesFor (levyRule "21017"),fun x => congrArg (Option.map Reply.restoreLevy) (resolve_by_cases (levyRule "21017") x)⟩
  | .salesBankFee =>
     ⟨"CA:7096@RTC7096.20132531",.salesBankFee,_,_,Question.restoreLevy,Reply.restoreLevy,
       casesFor (levyRule "7096"),fun x => congrArg (Option.map Reply.restoreLevy) (resolve_by_cases (levyRule "7096") x)⟩
  | .incomeBankFee =>
     ⟨"CA:21018@RTC21018.20053495",.incomeBankFee,_,_,Question.restoreLevy,Reply.restoreLevy,
       casesFor (levyRule "21018"),fun x => congrArg (Option.map Reply.restoreLevy) (resolve_by_cases (levyRule "21018") x)⟩
  | .lienCorrection =>
     ⟨"CA:7097@RTC7097.202247412",.lienCorrection,_,_,Question.releaseProperty,Reply.releaseProperty,
       casesFor (discharge "7097"),fun x => congrArg (Option.map Reply.releaseProperty) (resolve_by_cases (discharge "7097") x)⟩
  | .incomeLien =>
     ⟨"CA:21019@RTC21019.199760016",.incomeLien,_,_,Question.releaseProperty,Reply.releaseProperty,
       casesFor (discharge "21019"),fun x => congrArg (Option.map Reply.releaseProperty) (resolve_by_cases (discharge "21019") x)⟩
  | .permitMail =>
     ⟨"CA:7098@RTC7098.19896546",.permitMail,_,_,Question.releaseProperty,Reply.releaseProperty,
       casesFor (discharge "7098"),fun x => congrArg (Option.map Reply.releaseProperty) (resolve_by_cases (discharge "7098") x)⟩
  | .federalLien =>
     ⟨"US:6325",.federalLien,_,_,Question.releaseProperty,Reply.releaseProperty,
       casesFor (discharge "US:6325"),fun x => congrArg (Option.map Reply.releaseProperty) (resolve_by_cases (discharge "US:6325") x)⟩
  | .challengeValue =>
     ⟨"US:7426",.challengeValue,_,_,Question.releaseProperty,Reply.releaseProperty,
       casesFor (discharge "US:7426"),fun x => congrArg (Option.map Reply.releaseProperty) (resolve_by_cases (discharge "US:7426") x)⟩
  | .ownerReview =>
     ⟨"CA:19226@RTC19226.199993121",.ownerReview,_,_,Question.releaseProperty,Reply.releaseProperty,
       casesFor (discharge "19226"),fun x => congrArg (Option.map Reply.releaseProperty) (resolve_by_cases (discharge "19226") x)⟩
  | .hardshipLevy =>
     ⟨"US:6343",.hardshipLevy,_,_,Question.releaseProperty,Reply.releaseProperty,
       casesFor (discharge "US:6343"),fun x => congrArg (Option.map Reply.releaseProperty) (resolve_by_cases (discharge "US:6343") x)⟩
  | .failureToRelease =>
     ⟨"US:7432",.failureToRelease,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "US:7432"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "US:7432") x)⟩
  | .collectionHarm =>
     ⟨"US:7433",.collectionHarm,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "US:7433"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "US:7433") x)⟩
  | .salesDamages =>
     ⟨"CA:7099@RTC7099.198815741",.salesDamages,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "7099"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "7099") x)⟩
  | .incomeDamages =>
     ⟨"CA:21021@RTC21021.201686290",.incomeDamages,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "21021"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "21021") x)⟩
  | .irsExchanged =>
     ⟨"US:7435",.irsExchanged,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "US:7435"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "US:7435") x)⟩
  | .ftbExchanged =>
     ⟨"CA:21022@RTC21022.199760017",.ftbExchanged,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "21022"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "21022") x)⟩
  | .irsPrivilege =>
     ⟨"US:7525",.irsPrivilege,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "US:7525"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "US:7525") x)⟩
  | .salesPrivilege =>
     ⟨"CA:7099.1@RTC7099.1.20094111",.salesPrivilege,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "7099.1"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "7099.1") x)⟩
  | .incomePrivilege =>
     ⟨"CA:21028@RTC21028.20094112",.incomePrivilege,_,_,Question.courtRecovery,Reply.courtRecovery,
       casesFor (judicialEffect "21028"),fun x => congrArg (Option.map Reply.courtRecovery) (resolve_by_cases (judicialEffect "21028") x)⟩
  | .federalCosts =>
     ⟨"US:7430",.federalCosts,_,_,Question.proceedingExpenses,Reply.proceedingExpenses,
       casesFor (costRule "US:7430"),fun x => congrArg (Option.map Reply.proceedingExpenses) (resolve_by_cases (costRule "US:7430") x)⟩
  | .salesCosts =>
     ⟨"CA:7156@RTC7156.198815742",.salesCosts,_,_,Question.proceedingExpenses,Reply.proceedingExpenses,
       casesFor (costRule "7156"),fun x => congrArg (Option.map Reply.proceedingExpenses) (resolve_by_cases (costRule "7156") x)⟩
  | .incomeCosts =>
     ⟨"CA:19717@RTC19717.199993133",.incomeCosts,_,_,Question.proceedingExpenses,Reply.proceedingExpenses,
       casesFor (costRule "19717"),fun x => congrArg (Option.map Reply.proceedingExpenses) (resolve_by_cases (costRule "19717") x)⟩
  | .feesOnAppeal =>
     ⟨"CA:7091@RTC7091.200010526",.feesOnAppeal,_,_,Question.proceedingExpenses,Reply.proceedingExpenses,
       casesFor (costRule "7091"),fun x => congrArg (Option.map Reply.proceedingExpenses) (resolve_by_cases (costRule "7091") x)⟩
  | .incomeAppealFees =>
     ⟨"CA:21013@RTC21013.199993134",.incomeAppealFees,_,_,Question.proceedingExpenses,Reply.proceedingExpenses,
       casesFor (costRule "21013"),fun x => congrArg (Option.map Reply.proceedingExpenses) (resolve_by_cases (costRule "21013") x)⟩
  | .irsClosing =>
     ⟨"US:7121",.irsClosing,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "US:7121"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "US:7121") x)⟩
  | .ftbClosing =>
     ⟨"CA:19441@RTC19441.199472638",.ftbClosing,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "19441"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "19441") x)⟩
  | .irsCompromise =>
     ⟨"US:7122",.irsCompromise,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "US:7122"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "US:7122") x)⟩
  | .referralAppeals =>
     ⟨"US:7123",.referralAppeals,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "US:7123"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "US:7123") x)⟩
  | .ftbSettlement =>
     ⟨"CA:19442@RTC19442.20073091",.ftbSettlement,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "19442"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "19442") x)⟩
  | .salesSettlement =>
     ⟨"CA:7093.5@RTC7093.5.20235113",.salesSettlement,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "7093.5"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "7093.5") x)⟩
  | .ftbCompromise =>
     ⟨"CA:19443@RTC19443.20101453",.ftbCompromise,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "19443"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "19443") x)⟩
  | .expandedSales =>
     ⟨"CA:7093.6@RTC7093.6.202247410",.expandedSales,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "expanded7093.6"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "expanded7093.6") x)⟩
  | .limitedSales =>
     ⟨"CA:7093.6@RTC7093.6.202247411",.limitedSales,_,_,Question.resolutionByAgreement,Reply.resolutionByAgreement,
       casesFor (compromiseRule "restricted7093.6"),fun x => congrArg (Option.map Reply.resolutionByAgreement) (resolve_by_cases (compromiseRule "restricted7093.6") x)⟩
  | .depositRetail =>
     ⟨"CA:7101@RTC7101.201172711",.depositRetail,_,_,Question.receiptsAllocation,Reply.receiptsAllocation,
       casesFor (allocateReceipts "7101"),fun x => congrArg (Option.map Reply.receiptsAllocation) (resolve_by_cases (allocateReceipts "7101") x)⟩
  | .fiscalFund =>
     ⟨"CA:7101.3@RTC7101.3.2003137",.fiscalFund,_,_,Question.receiptsAllocation,Reply.receiptsAllocation,
       casesFor (allocateReceipts "7101.3"),fun x => congrArg (Option.map Reply.receiptsAllocation) (resolve_by_cases (allocateReceipts "7101.3") x)⟩
  | .quarterlyNet =>
     ⟨"CA:7102@RTC7102.201892186",.quarterlyNet,_,_,Question.receiptsAllocation,Reply.receiptsAllocation,
       casesFor (allocateReceipts "7102"),fun x => congrArg (Option.map Reply.receiptsAllocation) (resolve_by_cases (allocateReceipts "7102") x)⟩
  | .dieselTransfer =>
     ⟨"CA:7102.1@RTC7102.1.2022553",.dieselTransfer,_,_,Question.receiptsAllocation,Reply.receiptsAllocation,
       casesFor (allocateReceipts "7102.1"),fun x => congrArg (Option.map Reply.receiptsAllocation) (resolve_by_cases (allocateReceipts "7102.1") x)⟩
  | .venueFund =>
     ⟨"CA:7103@RTC7103.20243414",.venueFund,_,_,Question.receiptsAllocation,Reply.receiptsAllocation,
       casesFor (allocateReceipts "7103"),fun x => congrArg (Option.map Reply.receiptsAllocation) (resolve_by_cases (allocateReceipts "7103") x)⟩
  | .trafficRelief =>
     ⟨"CA:7104@RTC7104.2011296274",.trafficRelief,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7104"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7104") x)⟩
  | .noCityFunds =>
     ⟨"CA:7104.1@RTC7104.1.20037161",.noCityFunds,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7104.1"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7104.1") x)⟩
  | .investLater =>
     ⟨"CA:7104.2@RTC7104.2.201215",.investLater,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7104.2"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7104.2") x)⟩
  | .financeOrder =>
     ⟨"CA:7104.3@RTC7104.3.2013359",.financeOrder,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7104.3"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7104.3") x)⟩
  | .highwayAll =>
     ⟨"CA:7104.4@RTC7104.4.2015125",.highwayAll,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7104.4"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7104.4") x)⟩
  | .deferredEarlier =>
     ⟨"CA:7105@RTC7105.20133510",.deferredEarlier,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7105"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7105") x)⟩
  | .deferredHighway =>
     ⟨"CA:7105.1@RTC7105.1.20193210",.deferredHighway,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7105.1"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7105.1") x)⟩
  | .deferredLater =>
     ⟨"CA:7106@RTC7106.20071737",.deferredLater,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7106"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7106") x)⟩
  | .continuousFund =>
     ⟨"CA:7107@RTC7107.2005766",.continuousFund,_,_,Question.transportation,Reply.transportation,
       casesFor (investmentRule "7107"),fun x => congrArg (Option.map Reply.transportation) (resolve_by_cases (investmentRule "7107") x)⟩
  | .falseFiling =>
     ⟨"CA:7152@RTC7152.19949039",.falseFiling,_,_,Question.violations,Reply.violations,
       casesFor (punish "7152"),fun x => congrArg (Option.map Reply.violations) (resolve_by_cases (punish "7152") x)⟩
  | .generalOffense =>
     ⟨"CA:7153@RTC7153.1984149015",.generalOffense,_,_,Question.violations,Reply.violations,
       casesFor (punish "7153"),fun x => congrArg (Option.map Reply.violations) (resolve_by_cases (punish "7153") x)⟩
  | .rollingFelony =>
     ⟨"CA:7153.5@RTC7153.5.199490310",.rollingFelony,_,_,Question.violations,Reply.violations,
       casesFor (punish "7153.5"),fun x => congrArg (Option.map Reply.violations) (resolve_by_cases (punish "7153.5") x)⟩
  | .deviceOffenses =>
     ⟨"CA:7153.6@RTC7153.6.20135321",.deviceOffenses,_,_,Question.violations,Reply.violations,
       casesFor (punish "7153.6"),fun x => congrArg (Option.map Reply.violations) (resolve_by_cases (punish "7153.6") x)⟩
  | .criminalCalendar =>
     ⟨"CA:7154@RTC7154.19929028",.criminalCalendar,_,_,Question.violations,Reply.violations,
       casesFor (punish "7154"),fun x => congrArg (Option.map Reply.violations) (resolve_by_cases (punish "7154") x)⟩
  | .missingPermit =>
     ⟨"CA:7155@RTC7155.1984149016",.missingPermit,_,_,Question.violations,Reply.violations,
       casesFor (punish "7155"),fun x => congrArg (Option.map Reply.violations) (resolve_by_cases (punish "7155") x)⟩
  | .courtRestitution =>
     ⟨"CA:7157@RTC7157.201172712",.courtRestitution,_,_,Question.violations,Reply.violations,
       casesFor (punish "7157"),fun x => congrArg (Option.map Reply.violations) (resolve_by_cases (punish "7157") x)⟩
  | .sameQuarter =>
     ⟨"CA:7176@RTC7176.194136",.sameQuarter,_,_,Question.violations,Reply.violations,
       casesFor (punish "7176"),fun x => congrArg (Option.map Reply.violations) (resolve_by_cases (punish "7176") x)⟩

variable (sources : ReturnFocus → Paragraphs.Page)
def sourceKeys := LocalCases.keys sources checkedItems
def localCertificates (src : allBound sectionPlan sources) :=
     checkedItems.map (LocalCases.certify sectionPlan sources src)
theorem local_sections_complete (src : allBound sectionPlan sources) :
     Whole.complete (sourceKeys sources) (localCertificates sources src) 2025 :=
    LocalCases.table_complete _ _ _ src (by intro h; cases h)
end TaxLaw.ReturnsAndCollectionLaw

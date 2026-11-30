import TaxLaw.RealEstateRules
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open LocalCases (LocalRule allBound)

inductive RealtyFocus where
  | nextLien | unchangedPart | errorInBase | overridingMethod | replaceVines
  | readingDivision | twice | property | realEstate | improvement
  | solarInactive | movable | conditionalPersonal | valueStandards | interestRights
  | propertyPlat | board | taxAgency | revenueRegion | assessor
  | entryControls | lienDate | assessmentYear | stateAppraiser | securedRoll
  | machineRoll | noPaper | unsecured | includedChange | redeemCertificate
  | establishJoint | employeePlan | buyProperty | smallerPortion | otherTenantDied
  | realEstateStatement | firstHalf | control | flipOne | buyerNotifies
  | entityNotifies | countyStatement | preliminary | uniformReport | leaseOfExempt
  | governmental | insuranceTransfer | unrecordedUnits | notPublic | askDirectly
  | informationMissing | approvedLife | statementPenalty | successorPenalty | appealPenalty
  | residentPark | sequenceOfSales | residentMarina | nonresidence | originalSale
  | condemnation | definitionOfWork | catastrophe | plans | installedSolar
  | fireProtection | dwellingAccess | strengthen | access | catchRain
  | onlyThisChapter | additional | presentRoll | followingRoll | currentLevy
  | publicLeaseValue | fiscal | additionalRoll | eventValue | oldTaxableValue
  | newAppraisal | deemedComplete | notAnEscape | articleXIIIA | separateFixtures
  | beforeAnyChange | addedExemption | localEligibility | charityDeadline | netEnrollment
  | supplementDue | collectionCost | smallOrdinance | valuationNotice | missedMail
  | toAuditor | registerCharge | negativePay | collectorCharged | sendDisclosures
  | afterFive | secondCost | lienDefault | julyDefault | splitLevy
  | reserveFive | initialRollGrant | initialOnly | schoolShares | directDistrict
  | lateProceeds | commencement | originalOrLater | modernBase | unfinishedAppeal
  | newOwnerMustReport | deemedValid | fiveYearsFromSale | foreignClosing | closingChoice
  | unnotified | withholdingLiability | incomeAndCredit | taxAlreadyPaid | refundPayee
  | nonresidentCredit | withheldForYear | eciLandGain | foreignIncomeSale | capitalizedUnit
  | intangibles | unsalableStock | inventoryLevy | growersStock | documentedVessel
  | taxDebt | isCurrentLevy | rollByLien | taxSold | assessAtLien
  | possessionAndSecurity | militaryUnit | contractWarning | leaseToOwner | publicTenancy
  | oldGround | oilBefore | oilLater | videoAccess | airportTermCap
  | boardActs | controllerActs | countyMinimal | postmarkWithin | burdenOnProof
  | collectorFacsimile | digitalBOE | alternateClerk | abbreviate | saleAuthority
  | titleCollector | photoFee | paidCertificate | taxAgencyRecording | bondLienReport
  | noncountyTitle | sharedAudit | uniformAppraisal | stormCounty | stormSecond
  | quakeProperty | quakeFirst | quakeSupplement | temporaryPause | oldDelinquent
  | reportSupplement86 | averageDelinquency | certifiedAmount86 | stormRemit | stormExtra
  | stormAudit | stormReview | notifyOwners | reportFirst89 | reportSupplement89
  | certifiedAmount89 | quakeRemit | quakeExtra | quakeAudit | quakeReview
  | usOrConnected | eciDeductions | nraReturns | deemedTrade | lastFiscalYear
  | twoFuelRoutes | creditForTax | alienForeignCredit | partnerPayments | foreignPartner
  | alienPayee | foreignEntity | foreignExempt | virginLimit | corporateNEC
  | cargoGross | alienInPossession | specifiedIsland | puertoDeparture | territoryTests
  | virginPayment | viTaxRestriction | treasuryTransfer | islandNoticeFailure | mortgageReceipt
  | copyOfMortgage | abandonSecurity | releaseLoan | toAnotherBroker | issuerNotification
  deriving DecidableEq

def checkedItems : List RealtyFocus :=
  [.nextLien,.unchangedPart,.errorInBase,.overridingMethod,.replaceVines,
   .readingDivision,.twice,.property,.realEstate,.improvement,
   .solarInactive,.movable,.conditionalPersonal,.valueStandards,.interestRights,
   .propertyPlat,.board,.taxAgency,.revenueRegion,.assessor,
   .entryControls,.lienDate,.assessmentYear,.stateAppraiser,.securedRoll,
   .machineRoll,.noPaper,.unsecured,.includedChange,.redeemCertificate,
   .establishJoint,.employeePlan,.buyProperty,.smallerPortion,.otherTenantDied,
   .realEstateStatement,.firstHalf,.control,.flipOne,.buyerNotifies,
   .entityNotifies,.countyStatement,.preliminary,.uniformReport,.leaseOfExempt,
   .governmental,.insuranceTransfer,.unrecordedUnits,.notPublic,.askDirectly,
   .informationMissing,.approvedLife,.statementPenalty,.successorPenalty,.appealPenalty,
   .residentPark,.sequenceOfSales,.residentMarina,.nonresidence,.originalSale,
   .condemnation,.definitionOfWork,.catastrophe,.plans,.installedSolar,
   .fireProtection,.dwellingAccess,.strengthen,.access,.catchRain,
   .onlyThisChapter,.additional,.presentRoll,.followingRoll,.currentLevy,
   .publicLeaseValue,.fiscal,.additionalRoll,.eventValue,.oldTaxableValue,
   .newAppraisal,.deemedComplete,.notAnEscape,.articleXIIIA,.separateFixtures,
   .beforeAnyChange,.addedExemption,.localEligibility,.charityDeadline,.netEnrollment,
   .supplementDue,.collectionCost,.smallOrdinance,.valuationNotice,.missedMail,
   .toAuditor,.registerCharge,.negativePay,.collectorCharged,.sendDisclosures,
   .afterFive,.secondCost,.lienDefault,.julyDefault,.splitLevy,
   .reserveFive,.initialRollGrant,.initialOnly,.schoolShares,.directDistrict,
   .lateProceeds,.commencement,.originalOrLater,.modernBase,.unfinishedAppeal,
   .newOwnerMustReport,.deemedValid,.fiveYearsFromSale,.foreignClosing,.closingChoice,
   .unnotified,.withholdingLiability,.incomeAndCredit,.taxAlreadyPaid,.refundPayee,
   .nonresidentCredit,.withheldForYear,.eciLandGain,.foreignIncomeSale,.capitalizedUnit,
   .intangibles,.unsalableStock,.inventoryLevy,.growersStock,.documentedVessel,
   .taxDebt,.isCurrentLevy,.rollByLien,.taxSold,.assessAtLien,
   .possessionAndSecurity,.militaryUnit,.contractWarning,.leaseToOwner,.publicTenancy,
   .oldGround,.oilBefore,.oilLater,.videoAccess,.airportTermCap,
   .boardActs,.controllerActs,.countyMinimal,.postmarkWithin,.burdenOnProof,
   .collectorFacsimile,.digitalBOE,.alternateClerk,.abbreviate,.saleAuthority,
   .titleCollector,.photoFee,.paidCertificate,.taxAgencyRecording,.bondLienReport,
   .noncountyTitle,.sharedAudit,.uniformAppraisal,.stormCounty,.stormSecond,
   .quakeProperty,.quakeFirst,.quakeSupplement,.temporaryPause,.oldDelinquent,
   .reportSupplement86,.averageDelinquency,.certifiedAmount86,.stormRemit,.stormExtra,
   .stormAudit,.stormReview,.notifyOwners,.reportFirst89,.reportSupplement89,
   .certifiedAmount89,.quakeRemit,.quakeExtra,.quakeAudit,.quakeReview,
   .usOrConnected,.eciDeductions,.nraReturns,.deemedTrade,.lastFiscalYear,
   .twoFuelRoutes,.creditForTax,.alienForeignCredit,.partnerPayments,.foreignPartner,
   .alienPayee,.foreignEntity,.foreignExempt,.virginLimit,.corporateNEC,
   .cargoGross,.alienInPossession,.specifiedIsland,.puertoDeparture,.territoryTests,
   .virginPayment,.viTaxRestriction,.treasuryTransfer,.islandNoticeFailure,.mortgageReceipt,
   .copyOfMortgage,.abandonSecurity,.releaseLoan,.toAnotherBroker,.issuerNotification]

def sectionPlan : RealtyFocus → LocalRule library
  | .nextLien =>
     ⟨"CA:50@RTC50.2017801",.nextLien,_,_,Question.enterBase,Reply.enterBase,
       casesFor (rollEntry "50"),fun x => congrArg (Option.map Reply.enterBase) (resolve_by_cases (rollEntry "50") x)⟩
  | .unchangedPart =>
     ⟨"CA:71@RTC71.2017802",.unchangedPart,_,_,Question.enterBase,Reply.enterBase,
       casesFor (rollEntry "71"),fun x => congrArg (Option.map Reply.enterBase) (resolve_by_cases (rollEntry "71") x)⟩
  | .errorInBase =>
     ⟨"CA:51.5@RTC51.5.19901262",.errorInBase,_,_,Question.initialValue,Reply.initialValue,
       casesFor (initialValue "51.5"),fun x => congrArg (Option.map Reply.initialValue) (resolve_by_cases (initialValue "51.5") x)⟩
  | .overridingMethod =>
     ⟨"CA:52@RTC52.1979242",.overridingMethod,_,_,Question.initialValue,Reply.initialValue,
       casesFor (initialValue "52"),fun x => congrArg (Option.map Reply.initialValue) (resolve_by_cases (initialValue "52") x)⟩
  | .replaceVines =>
     ⟨"CA:53@RTC53.20002721",.replaceVines,_,_,Question.initialValue,Reply.initialValue,
       casesFor (initialValue "53"),fun x => congrArg (Option.map Reply.initialValue) (resolve_by_cases (initialValue "53") x)⟩
  | .readingDivision =>
     ⟨"CA:101@RTC101.1939154",.readingDivision,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "101"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "101") x)⟩
  | .twice =>
     ⟨"CA:102@RTC102.1939154",.twice,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "102"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "102") x)⟩
  | .property =>
     ⟨"CA:103@RTC103.1939154",.property,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "103"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "103") x)⟩
  | .realEstate =>
     ⟨"CA:104@RTC104.1939154",.realEstate,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "104"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "104") x)⟩
  | .improvement =>
     ⟨"CA:105@RTC105.2020583",.improvement,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "105"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "105") x)⟩
  | .solarInactive =>
     ⟨"CA:105@RTC105.2020584",.solarInactive,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "105:contingent"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "105:contingent") x)⟩
  | .movable =>
     ⟨"CA:106@RTC106.2020585",.movable,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "106"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "106") x)⟩
  | .conditionalPersonal =>
     ⟨"CA:106@RTC106.2020586",.conditionalPersonal,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "106:contingent"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "106:contingent") x)⟩
  | .valueStandards =>
     ⟨"CA:110.5@RTC110.5.1978292",.valueStandards,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "110.5"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "110.5") x)⟩
  | .interestRights =>
     ⟨"CA:115@RTC115.1939154",.interestRights,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "115"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "115") x)⟩
  | .propertyPlat =>
     ⟨"CA:116@RTC116.1939154",.propertyPlat,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "116"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "116") x)⟩
  | .board =>
     ⟨"CA:119@RTC119.1939154",.board,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "119"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "119") x)⟩
  | .taxAgency =>
     ⟨"CA:121@RTC121.19418",.taxAgency,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "121"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "121") x)⟩
  | .revenueRegion =>
     ⟨"CA:122@RTC122.1939154",.revenueRegion,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "122"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "122") x)⟩
  | .assessor =>
     ⟨"CA:128@RTC128.1939154",.assessor,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "128"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "128") x)⟩
  | .entryControls =>
     ⟨"CA:136@RTC136.19804114",.entryControls,_,_,Question.definedTerm,Reply.definedTerm,
       casesFor (classify "136"),fun x => congrArg (Option.map Reply.definedTerm) (resolve_by_cases (classify "136") x)⟩
  | .lienDate =>
     ⟨"CA:117@RTC117.1939154",.lienDate,_,_,Question.lienCalendar,Reply.lienCalendar,
       casesFor (assessmentWindow "117"),fun x => congrArg (Option.map Reply.lienCalendar) (resolve_by_cases (assessmentWindow "117") x)⟩
  | .assessmentYear =>
     ⟨"CA:118@RTC118.1939154",.assessmentYear,_,_,Question.lienCalendar,Reply.lienCalendar,
       casesFor (assessmentWindow "118"),fun x => congrArg (Option.map Reply.lienCalendar) (resolve_by_cases (assessmentWindow "118") x)⟩
  | .stateAppraiser =>
     ⟨"CA:108@RTC108.1974311",.stateAppraiser,_,_,Question.rollPart,Reply.rollPart,
       casesFor (enrollAssessment "108"),fun x => congrArg (Option.map Reply.rollPart) (resolve_by_cases (enrollAssessment "108") x)⟩
  | .securedRoll =>
     ⟨"CA:109@RTC109.1939154",.securedRoll,_,_,Question.rollPart,Reply.rollPart,
       casesFor (enrollAssessment "109"),fun x => congrArg (Option.map Reply.rollPart) (resolve_by_cases (enrollAssessment "109") x)⟩
  | .machineRoll =>
     ⟨"CA:109.5@RTC109.5.19711238",.machineRoll,_,_,Question.rollPart,Reply.rollPart,
       casesFor (enrollAssessment "109.5"),fun x => congrArg (Option.map Reply.rollPart) (resolve_by_cases (enrollAssessment "109.5") x)⟩
  | .noPaper =>
     ⟨"CA:109.6@RTC109.6.1972776",.noPaper,_,_,Question.rollPart,Reply.rollPart,
       casesFor (enrollAssessment "109.6"),fun x => congrArg (Option.map Reply.rollPart) (resolve_by_cases (enrollAssessment "109.6") x)⟩
  | .unsecured =>
     ⟨"CA:134@RTC134.197931",.unsecured,_,_,Question.rollPart,Reply.rollPart,
       casesFor (enrollAssessment "134"),fun x => congrArg (Option.map Reply.rollPart) (resolve_by_cases (enrollAssessment "134") x)⟩
  | .includedChange =>
     ⟨"CA:61@RTC61.20106542",.includedChange,_,_,Question.realtyChange,Reply.realtyChange,
       casesFor (transferAnalysis "61"),fun x => congrArg (Option.map Reply.realtyChange) (resolve_by_cases (transferAnalysis "61") x)⟩
  | .redeemCertificate =>
     ⟨"CA:62.11@RTC62.11.20072772",.redeemCertificate,_,_,Question.realtyChange,Reply.realtyChange,
       casesFor (transferAnalysis "62.11"),fun x => congrArg (Option.map Reply.realtyChange) (resolve_by_cases (transferAnalysis "62.11") x)⟩
  | .establishJoint =>
     ⟨"CA:65@RTC65.198812711",.establishJoint,_,_,Question.realtyChange,Reply.realtyChange,
       casesFor (transferAnalysis "65"),fun x => congrArg (Option.map Reply.realtyChange) (resolve_by_cases (transferAnalysis "65") x)⟩
  | .employeePlan =>
     ⟨"CA:66@RTC66.19999415",.employeePlan,_,_,Question.realtyChange,Reply.realtyChange,
       casesFor (transferAnalysis "66"),fun x => congrArg (Option.map Reply.realtyChange) (resolve_by_cases (transferAnalysis "66") x)⟩
  | .buyProperty =>
     ⟨"CA:67@RTC67.1979242",.buyProperty,_,_,Question.realtyChange,Reply.realtyChange,
       casesFor (transferAnalysis "67"),fun x => congrArg (Option.map Reply.realtyChange) (resolve_by_cases (transferAnalysis "67") x)⟩
  | .smallerPortion =>
     ⟨"CA:65.1@RTC65.1.198111415",.smallerPortion,_,_,Question.portion,Reply.portion,
       casesFor (yearOfDeeds "65.1"),fun x => congrArg (Option.map Reply.portion) (resolve_by_cases (yearOfDeeds "65.1") x)⟩
  | .otherTenantDied =>
     ⟨"CA:62.3@RTC62.3.20127811",.otherTenantDied,_,_,Question.survivingOwner,Reply.survivingOwner,
       casesFor (survivingOwner "62.3"),fun x => congrArg (Option.map Reply.survivingOwner) (resolve_by_cases (survivingOwner "62.3") x)⟩
  | .realEstateStatement =>
     ⟨"US:6045",.realEstateStatement,_,_,Question.reportDeed,Reply.reportDeed,
       casesFor (saleReporting "US:6045"),fun x => congrArg (Option.map Reply.reportDeed) (resolve_by_cases (saleReporting "US:6045") x)⟩
  | .firstHalf =>
     ⟨"CA:75.18@RTC75.18.19954994",.firstHalf,_,_,Question.afterSupplement,Reply.afterSupplement,
       casesFor (nextRoll "75.18"),fun x => congrArg (Option.map Reply.afterSupplement) (resolve_by_cases (nextRoll "75.18") x)⟩
  | .control =>
     ⟨"CA:64@RTC64.199983170",.control,_,_,Question.entityProperty,Reply.entityProperty,
       casesFor (takeovers "64"),fun x => congrArg (Option.map Reply.entityProperty) (resolve_by_cases (takeovers "64") x)⟩
  | .flipOne =>
     ⟨"CA:64.1@RTC64.1.20214242",.flipOne,_,_,Question.entityProperty,Reply.entityProperty,
       casesFor (takeovers "64.1"),fun x => congrArg (Option.map Reply.entityProperty) (resolve_by_cases (takeovers "64.1") x)⟩
  | .buyerNotifies =>
     ⟨"CA:480.1@RTC480.1.20183758",.buyerNotifies,_,_,Question.entityProperty,Reply.entityProperty,
       casesFor (takeovers "480.1"),fun x => congrArg (Option.map Reply.entityProperty) (resolve_by_cases (takeovers "480.1") x)⟩
  | .entityNotifies =>
     ⟨"CA:480.2@RTC480.2.20183759",.entityNotifies,_,_,Question.entityProperty,Reply.entityProperty,
       casesFor (takeovers "480.2"),fun x => congrArg (Option.map Reply.entityProperty) (resolve_by_cases (takeovers "480.2") x)⟩
  | .countyStatement =>
     ⟨"CA:480@RTC480.20154546",.countyStatement,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "480"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "480") x)⟩
  | .preliminary =>
     ⟨"CA:480.3@RTC480.3.2009677",.preliminary,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "480.3"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "480.3") x)⟩
  | .uniformReport =>
     ⟨"CA:480.4@RTC480.4.2009678",.uniformReport,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "480.4"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "480.4") x)⟩
  | .leaseOfExempt =>
     ⟨"CA:480.5@RTC480.5.19908923",.leaseOfExempt,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "480.5"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "480.5") x)⟩
  | .governmental =>
     ⟨"CA:480.6@RTC480.6.19961714",.governmental,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "480.6"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "480.6") x)⟩
  | .insuranceTransfer =>
     ⟨"CA:480.7@RTC480.7.19959332",.insuranceTransfer,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "480.7"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "480.7") x)⟩
  | .unrecordedUnits =>
     ⟨"CA:480.8@RTC480.8.20074502",.unrecordedUnits,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "480.8"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "480.8") x)⟩
  | .notPublic =>
     ⟨"CA:481@RTC481.19852003",.notPublic,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "481"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "481") x)⟩
  | .askDirectly =>
     ⟨"CA:484@RTC484.1979242",.askDirectly,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "484"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "484") x)⟩
  | .informationMissing =>
     ⟨"CA:485@RTC485.1981714399",.informationMissing,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "485"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "485") x)⟩
  | .approvedLife =>
     ⟨"CA:487@RTC487.19959333",.approvedLife,_,_,Question.countyNotice,Reply.countyNotice,
       casesFor (countyNotice "487"),fun x => congrArg (Option.map Reply.countyNotice) (resolve_by_cases (countyNotice "487") x)⟩
  | .statementPenalty =>
     ⟨"CA:482@RTC482.20154547",.statementPenalty,_,_,Question.missedNotice,Reply.missedNotice,
       casesFor (filingConsequence "482"),fun x => congrArg (Option.map Reply.missedNotice) (resolve_by_cases (filingConsequence "482") x)⟩
  | .successorPenalty =>
     ⟨"CA:482.1@RTC482.1.1981114112",.successorPenalty,_,_,Question.missedNotice,Reply.missedNotice,
       casesFor (filingConsequence "482.1"),fun x => congrArg (Option.map Reply.missedNotice) (resolve_by_cases (filingConsequence "482.1") x)⟩
  | .appealPenalty =>
     ⟨"CA:483@RTC483.20155012",.appealPenalty,_,_,Question.missedNotice,Reply.missedNotice,
       casesFor (filingConsequence "483"),fun x => congrArg (Option.map Reply.missedNotice) (resolve_by_cases (filingConsequence "483") x)⟩
  | .residentPark =>
     ⟨"CA:62.1@RTC62.1.20233121",.residentPark,_,_,Question.residentsBuy,Reply.residentsBuy,
       casesFor (parkOrMarina "62.1"),fun x => congrArg (Option.map Reply.residentsBuy) (resolve_by_cases (parkOrMarina "62.1") x)⟩
  | .sequenceOfSales =>
     ⟨"CA:62.2@RTC62.2.20027753",.sequenceOfSales,_,_,Question.residentsBuy,Reply.residentsBuy,
       casesFor (parkOrMarina "62.2"),fun x => congrArg (Option.map Reply.residentsBuy) (resolve_by_cases (parkOrMarina "62.2") x)⟩
  | .residentMarina =>
     ⟨"CA:62.5@RTC62.5.20233122",.residentMarina,_,_,Question.residentsBuy,Reply.residentsBuy,
       casesFor (parkOrMarina "62.5"),fun x => congrArg (Option.map Reply.residentsBuy) (resolve_by_cases (parkOrMarina "62.5") x)⟩
  | .nonresidence =>
     ⟨"CA:63.1@RTC63.1.20255391",.nonresidence,_,_,Question.historicalBase,Reply.historicalBase,
       casesFor (baseRelief "63.1"),fun x => congrArg (Option.map Reply.historicalBase) (resolve_by_cases (baseRelief "63.1") x)⟩
  | .originalSale =>
     ⟨"CA:69.5@RTC69.5.20113514",.originalSale,_,_,Question.historicalBase,Reply.historicalBase,
       casesFor (baseRelief "69.5"),fun x => congrArg (Option.map Reply.historicalBase) (resolve_by_cases (baseRelief "69.5") x)⟩
  | .condemnation =>
     ⟨"CA:68@RTC68.20154543",.condemnation,_,_,Question.historicalBase,Reply.historicalBase,
       casesFor (baseRelief "68"),fun x => congrArg (Option.map Reply.historicalBase) (resolve_by_cases (baseRelief "68") x)⟩
  | .definitionOfWork =>
     ⟨"CA:70@RTC70.20083361",.definitionOfWork,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "70"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "70") x)⟩
  | .catastrophe =>
     ⟨"CA:70.5@RTC70.5.20255491",.catastrophe,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "70.5"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "70.5") x)⟩
  | .plans =>
     ⟨"CA:72@RTC72.201932918",.plans,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "72"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "72") x)⟩
  | .installedSolar =>
     ⟨"CA:73@RTC73.20253281.5",.installedSolar,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "73"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "73") x)⟩
  | .fireProtection =>
     ⟨"CA:74@RTC74.19992001",.fireProtection,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "74"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "74") x)⟩
  | .dwellingAccess =>
     ⟨"CA:74.3@RTC74.3.1994146191",.dwellingAccess,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "74.3"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "74.3") x)⟩
  | .strengthen =>
     ⟨"CA:74.5@RTC74.5.20113515",.strengthen,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "74.5"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "74.5") x)⟩
  | .access =>
     ⟨"CA:74.6@RTC74.6.20113516",.access,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "74.6"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "74.6") x)⟩
  | .catchRain =>
     ⟨"CA:74.8@RTC74.8.201811",.catchRain,_,_,Question.newImprovement,Reply.newImprovement,
       casesFor (siteImprovement "74.8"),fun x => congrArg (Option.map Reply.newImprovement) (resolve_by_cases (siteImprovement "74.8") x)⟩
  | .onlyThisChapter =>
     ⟨"CA:75@RTC75.19849461.5",.onlyThisChapter,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75") x)⟩
  | .additional =>
     ⟨"CA:75.1@RTC75.1.1983498133",.additional,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.1"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.1") x)⟩
  | .presentRoll =>
     ⟨"CA:75.2@RTC75.2.1983498133",.presentRoll,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.2"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.2") x)⟩
  | .followingRoll =>
     ⟨"CA:75.3@RTC75.3.1983498133",.followingRoll,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.3"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.3") x)⟩
  | .currentLevy =>
     ⟨"CA:75.4@RTC75.4.198311021.5",.currentLevy,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.4"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.4") x)⟩
  | .publicLeaseValue =>
     ⟨"CA:75.5@RTC75.5.20004061",.publicLeaseValue,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.5"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.5") x)⟩
  | .fiscal =>
     ⟨"CA:75.6@RTC75.6.1983498133",.fiscal,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.6"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.6") x)⟩
  | .additionalRoll =>
     ⟨"CA:75.7@RTC75.7.1983498133",.additionalRoll,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.7"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.7") x)⟩
  | .eventValue =>
     ⟨"CA:75.8@RTC75.8.1983498133",.eventValue,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.8"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.8") x)⟩
  | .oldTaxableValue =>
     ⟨"CA:75.9@RTC75.9.19874981",.oldTaxableValue,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.9"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.9") x)⟩
  | .newAppraisal =>
     ⟨"CA:75.10@RTC75.10.19979407",.newAppraisal,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.10"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.10") x)⟩
  | .deemedComplete =>
     ⟨"CA:75.12@RTC75.12.20136073",.deemedComplete,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.12"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.12") x)⟩
  | .notAnEscape =>
     ⟨"CA:75.13@RTC75.13.19849466",.notAnEscape,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.13"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.13") x)⟩
  | .articleXIIIA =>
     ⟨"CA:75.14@RTC75.14.198311025",.articleXIIIA,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.14"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.14") x)⟩
  | .separateFixtures =>
     ⟨"CA:75.15@RTC75.15.19954993",.separateFixtures,_,_,Question.supplemental,Reply.supplemental,
       casesFor (supplementalTerms "75.15"),fun x => congrArg (Option.map Reply.supplemental) (resolve_by_cases (supplementalTerms "75.15") x)⟩
  | .beforeAnyChange =>
     ⟨"CA:75.20@RTC75.20.198311026",.beforeAnyChange,_,_,Question.claimTiming,Reply.claimTiming,
       casesFor (newExemption "75.20"),fun x => congrArg (Option.map Reply.claimTiming) (resolve_by_cases (newExemption "75.20") x)⟩
  | .addedExemption =>
     ⟨"CA:75.21@RTC75.21.2025722",.addedExemption,_,_,Question.claimTiming,Reply.claimTiming,
       casesFor (newExemption "75.21"),fun x => congrArg (Option.map Reply.claimTiming) (resolve_by_cases (newExemption "75.21") x)⟩
  | .localEligibility =>
     ⟨"CA:75.22@RTC75.22.19849467",.localEligibility,_,_,Question.claimTiming,Reply.claimTiming,
       casesFor (newExemption "75.22"),fun x => congrArg (Option.map Reply.claimTiming) (resolve_by_cases (newExemption "75.22") x)⟩
  | .charityDeadline =>
     ⟨"CA:75.24@RTC75.24.20082011",.charityDeadline,_,_,Question.claimTiming,Reply.claimTiming,
       casesFor (newExemption "75.24"),fun x => congrArg (Option.map Reply.claimTiming) (resolve_by_cases (newExemption "75.24") x)⟩
  | .netEnrollment =>
     ⟨"CA:75.11@RTC75.11.20196692",.netEnrollment,_,_,Question.realBilling,Reply.realBilling,
       casesFor (billRule "75.11"),fun x => congrArg (Option.map Reply.realBilling) (resolve_by_cases (billRule "75.11") x)⟩
  | .supplementDue =>
     ⟨"CA:75.41@RTC75.41.1996108711",.supplementDue,_,_,Question.realBilling,Reply.realBilling,
       casesFor (billRule "75.41"),fun x => congrArg (Option.map Reply.realBilling) (resolve_by_cases (billRule "75.41") x)⟩
  | .collectionCost =>
     ⟨"CA:4986.8@RTC4986.8.199552714",.collectionCost,_,_,Question.realBilling,Reply.realBilling,
       casesFor (billRule "4986.8"),fun x => congrArg (Option.map Reply.realBilling) (resolve_by_cases (billRule "4986.8") x)⟩
  | .smallOrdinance =>
     ⟨"CA:75.55@RTC75.55.20027757",.smallOrdinance,_,_,Question.realBilling,Reply.realBilling,
       casesFor (billRule "75.55"),fun x => congrArg (Option.map Reply.realBilling) (resolve_by_cases (billRule "75.55") x)⟩
  | .valuationNotice =>
     ⟨"CA:75.31@RTC75.31.20101851",.valuationNotice,_,_,Question.appealSupplement,Reply.appealSupplement,
       casesFor (noticeRule "75.31"),fun x => congrArg (Option.map Reply.appealSupplement) (resolve_by_cases (noticeRule "75.31") x)⟩
  | .missedMail =>
     ⟨"CA:75.32@RTC75.32.198494610",.missedMail,_,_,Question.appealSupplement,Reply.appealSupplement,
       casesFor (noticeRule "75.32"),fun x => congrArg (Option.map Reply.appealSupplement) (resolve_by_cases (noticeRule "75.32") x)⟩
  | .toAuditor =>
     ⟨"CA:75.40@RTC75.40.198494611",.toAuditor,_,_,Question.appealSupplement,Reply.appealSupplement,
       casesFor (noticeRule "75.40"),fun x => congrArg (Option.map Reply.appealSupplement) (resolve_by_cases (noticeRule "75.40") x)⟩
  | .registerCharge =>
     ⟨"CA:75.42@RTC75.42.198494613",.registerCharge,_,_,Question.appealSupplement,Reply.appealSupplement,
       casesFor (noticeRule "75.42"),fun x => congrArg (Option.map Reply.appealSupplement) (resolve_by_cases (noticeRule "75.42") x)⟩
  | .negativePay =>
     ⟨"CA:75.43@RTC75.43.19866083",.negativePay,_,_,Question.appealSupplement,Reply.appealSupplement,
       casesFor (noticeRule "75.43"),fun x => congrArg (Option.map Reply.appealSupplement) (resolve_by_cases (noticeRule "75.43") x)⟩
  | .collectorCharged =>
     ⟨"CA:75.50@RTC75.50.198494616",.collectorCharged,_,_,Question.appealSupplement,Reply.appealSupplement,
       casesFor (noticeRule "75.50"),fun x => congrArg (Option.map Reply.appealSupplement) (resolve_by_cases (noticeRule "75.50") x)⟩
  | .sendDisclosures =>
     ⟨"CA:75.51@RTC75.51.20027756",.sendDisclosures,_,_,Question.appealSupplement,Reply.appealSupplement,
       casesFor (noticeRule "75.51"),fun x => congrArg (Option.map Reply.appealSupplement) (resolve_by_cases (noticeRule "75.51") x)⟩
  | .afterFive =>
     ⟨"CA:75.52@RTC75.52.20073402",.afterFive,_,_,Question.rollDefault,Reply.rollDefault,
       casesFor (unpaidRule "75.52"),fun x => congrArg (Option.map Reply.rollDefault) (resolve_by_cases (unpaidRule "75.52") x)⟩
  | .secondCost =>
     ⟨"CA:2621@RTC2621.20224512",.secondCost,_,_,Question.rollDefault,Reply.rollDefault,
       casesFor (unpaidRule "2621"),fun x => congrArg (Option.map Reply.rollDefault) (resolve_by_cases (unpaidRule "2621") x)⟩
  | .lienDefault =>
     ⟨"CA:75.53@RTC75.53.198614205",.lienDefault,_,_,Question.rollDefault,Reply.rollDefault,
       casesFor (unpaidRule "75.53"),fun x => congrArg (Option.map Reply.rollDefault) (resolve_by_cases (unpaidRule "75.53") x)⟩
  | .julyDefault =>
     ⟨"CA:3436@RTC3436.199252323",.julyDefault,_,_,Question.rollDefault,Reply.rollDefault,
       casesFor (unpaidRule "3436"),fun x => congrArg (Option.map Reply.rollDefault) (resolve_by_cases (unpaidRule "3436") x)⟩
  | .splitLevy =>
     ⟨"CA:75.54@RTC75.54.19968007",.splitLevy,_,_,Question.rollDefault,Reply.rollDefault,
       casesFor (unpaidRule "75.54"),fun x => congrArg (Option.map Reply.rollDefault) (resolve_by_cases (unpaidRule "75.54") x)⟩
  | .reserveFive =>
     ⟨"CA:75.60@RTC75.60.1996108712",.reserveFive,_,_,Question.supplementFunds,Reply.supplementFunds,
       casesFor (revenueRule "75.60"),fun x => congrArg (Option.map Reply.supplementFunds) (resolve_by_cases (revenueRule "75.60") x)⟩
  | .initialRollGrant =>
     ⟨"CA:75.65@RTC75.65.19848461",.initialRollGrant,_,_,Question.supplementFunds,Reply.supplementFunds,
       casesFor (revenueRule "75.65"),fun x => congrArg (Option.map Reply.supplementFunds) (resolve_by_cases (revenueRule "75.65") x)⟩
  | .initialOnly =>
     ⟨"CA:75.66@RTC75.66.1983110216.5",.initialOnly,_,_,Question.supplementFunds,Reply.supplementFunds,
       casesFor (revenueRule "75.66"),fun x => congrArg (Option.map Reply.supplementFunds) (resolve_by_cases (revenueRule "75.66") x)⟩
  | .schoolShares =>
     ⟨"CA:75.70@RTC75.70.20142888",.schoolShares,_,_,Question.supplementFunds,Reply.supplementFunds,
       casesFor (revenueRule "75.70"),fun x => congrArg (Option.map Reply.supplementFunds) (resolve_by_cases (revenueRule "75.70") x)⟩
  | .directDistrict =>
     ⟨"CA:75.71@RTC75.71.19844482",.directDistrict,_,_,Question.supplementFunds,Reply.supplementFunds,
       casesFor (revenueRule "75.71"),fun x => congrArg (Option.map Reply.supplementFunds) (resolve_by_cases (revenueRule "75.71") x)⟩
  | .lateProceeds =>
     ⟨"CA:75.72@RTC75.72.1985106118",.lateProceeds,_,_,Question.supplementFunds,Reply.supplementFunds,
       casesFor (revenueRule "75.72"),fun x => congrArg (Option.map Reply.supplementFunds) (resolve_by_cases (revenueRule "75.72") x)⟩
  | .commencement =>
     ⟨"CA:75.80@RTC75.80.1983110217.5",.commencement,_,_,Question.supplementFunds,Reply.supplementFunds,
       casesFor (revenueRule "75.80"),fun x => congrArg (Option.map Reply.supplementFunds) (resolve_by_cases (revenueRule "75.80") x)⟩
  | .originalOrLater =>
     ⟨"CA:80@RTC80.19875373",.originalOrLater,_,_,Question.reviewHouse,Reply.reviewHouse,
       casesFor (baseAppeal "80"),fun x => congrArg (Option.map Reply.reviewHouse) (resolve_by_cases (baseAppeal "80") x)⟩
  | .modernBase =>
     ⟨"CA:81@RTC81.1979242",.modernBase,_,_,Question.reviewHouse,Reply.reviewHouse,
       casesFor (baseAppeal "81"),fun x => congrArg (Option.map Reply.reviewHouse) (resolve_by_cases (baseAppeal "81") x)⟩
  | .unfinishedAppeal =>
     ⟨"CA:82@RTC82.2017803",.unfinishedAppeal,_,_,Question.reviewHouse,Reply.reviewHouse,
       casesFor (baseAppeal "82"),fun x => congrArg (Option.map Reply.reviewHouse) (resolve_by_cases (baseAppeal "82") x)⟩
  | .newOwnerMustReport =>
     ⟨"CA:90@RTC90.1979242",.newOwnerMustReport,_,_,Question.reviewHouse,Reply.reviewHouse,
       casesFor (baseAppeal "90"),fun x => congrArg (Option.map Reply.reviewHouse) (resolve_by_cases (baseAppeal "90") x)⟩
  | .deemedValid =>
     ⟨"CA:175@RTC175.19888305",.deemedValid,_,_,Question.reviewHouse,Reply.reviewHouse,
       casesFor (baseAppeal "175"),fun x => congrArg (Option.map Reply.reviewHouse) (resolve_by_cases (baseAppeal "175") x)⟩
  | .fiveYearsFromSale =>
     ⟨"CA:177@RTC177.19531655",.fiveYearsFromSale,_,_,Question.reviewHouse,Reply.reviewHouse,
       casesFor (baseAppeal "177"),fun x => congrArg (Option.map Reply.reviewHouse) (resolve_by_cases (baseAppeal "177") x)⟩
  | .foreignClosing =>
     ⟨"US:1445",.foreignClosing,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "US:1445"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "US:1445") x)⟩
  | .closingChoice =>
     ⟨"CA:18662@RTC18662.2021661",.closingChoice,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "18662"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "18662") x)⟩
  | .unnotified =>
     ⟨"CA:18668@RTC18668.20083054",.unnotified,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "18668"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "18668") x)⟩
  | .withholdingLiability =>
     ⟨"US:1461",.withholdingLiability,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "US:1461"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "US:1461") x)⟩
  | .incomeAndCredit =>
     ⟨"US:1462",.incomeAndCredit,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "US:1462"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "US:1462") x)⟩
  | .taxAlreadyPaid =>
     ⟨"US:1463",.taxAlreadyPaid,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "US:1463"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "US:1463") x)⟩
  | .refundPayee =>
     ⟨"US:1464",.refundPayee,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "US:1464"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "US:1464") x)⟩
  | .nonresidentCredit =>
     ⟨"US:33",.nonresidentCredit,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "US:33"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "US:33") x)⟩
  | .withheldForYear =>
     ⟨"CA:19002@RTC19002.2025735",.withheldForYear,_,_,Question.foreignPayments,Reply.foreignPayments,
       casesFor (holdingConsequences "19002"),fun x => congrArg (Option.map Reply.foreignPayments) (resolve_by_cases (holdingConsequences "19002") x)⟩
  | .eciLandGain =>
     ⟨"US:897",.eciLandGain,_,_,Question.directIndividualSale,Reply.directIndividualSale,
       casesFor (foreignGainRule "US:897"),fun x => congrArg (Option.map Reply.directIndividualSale) (resolve_by_cases (foreignGainRule "US:897") x)⟩
  | .foreignIncomeSale =>
     ⟨"US:871",.foreignIncomeSale,_,_,Question.directIndividualSale,Reply.directIndividualSale,
       casesFor (foreignGainRule "US:871"),fun x => congrArg (Option.map Reply.directIndividualSale) (resolve_by_cases (foreignGainRule "US:871") x)⟩
  | .capitalizedUnit =>
     ⟨"CA:110@RTC110.19987831",.capitalizedUnit,_,_,Question.assetsInPurchase,Reply.assetsInPurchase,
       casesFor (unitLevy "110"),fun x => congrArg (Option.map Reply.assetsInPurchase) (resolve_by_cases (unitLevy "110") x)⟩
  | .intangibles =>
     ⟨"CA:212@RTC212.19954986",.intangibles,_,_,Question.assetsInPurchase,Reply.assetsInPurchase,
       casesFor (unitLevy "212"),fun x => congrArg (Option.map Reply.assetsInPurchase) (resolve_by_cases (unitLevy "212") x)⟩
  | .unsalableStock =>
     ⟨"CA:129@RTC129.198614206",.unsalableStock,_,_,Question.assetsInPurchase,Reply.assetsInPurchase,
       casesFor (unitLevy "129"),fun x => congrArg (Option.map Reply.assetsInPurchase) (resolve_by_cases (unitLevy "129") x)⟩
  | .inventoryLevy =>
     ⟨"CA:219@RTC219.19804118",.inventoryLevy,_,_,Question.assetsInPurchase,Reply.assetsInPurchase,
       casesFor (unitLevy "219"),fun x => congrArg (Option.map Reply.assetsInPurchase) (resolve_by_cases (unitLevy "219") x)⟩
  | .growersStock =>
     ⟨"CA:223@RTC223.1968236",.growersStock,_,_,Question.assetsInPurchase,Reply.assetsInPurchase,
       casesFor (unitLevy "223"),fun x => congrArg (Option.map Reply.assetsInPurchase) (resolve_by_cases (unitLevy "223") x)⟩
  | .documentedVessel =>
     ⟨"CA:130@RTC130.1975224",.documentedVessel,_,_,Question.assetsInPurchase,Reply.assetsInPurchase,
       casesFor (unitLevy "130"),fun x => congrArg (Option.map Reply.assetsInPurchase) (resolve_by_cases (unitLevy "130") x)⟩
  | .taxDebt =>
     ⟨"CA:123@RTC123.19849881",.taxDebt,_,_,Question.lienPoint,Reply.lienPoint,
       casesFor (applyLienDefinition "123"),fun x => congrArg (Option.map Reply.lienPoint) (resolve_by_cases (applyLienDefinition "123") x)⟩
  | .isCurrentLevy =>
     ⟨"CA:124@RTC124.19849881.1",.isCurrentLevy,_,_,Question.lienPoint,Reply.lienPoint,
       casesFor (applyLienDefinition "124"),fun x => congrArg (Option.map Reply.lienPoint) (resolve_by_cases (applyLienDefinition "124") x)⟩
  | .rollByLien =>
     ⟨"CA:125@RTC125.1939154",.rollByLien,_,_,Question.lienPoint,Reply.lienPoint,
       casesFor (applyLienDefinition "125"),fun x => congrArg (Option.map Reply.lienPoint) (resolve_by_cases (applyLienDefinition "125") x)⟩
  | .taxSold =>
     ⟨"CA:126@RTC126.19849881.5",.taxSold,_,_,Question.lienPoint,Reply.lienPoint,
       casesFor (applyLienDefinition "126"),fun x => congrArg (Option.map Reply.lienPoint) (resolve_by_cases (applyLienDefinition "126") x)⟩
  | .assessAtLien =>
     ⟨"CA:401.3@RTC401.3.19866089",.assessAtLien,_,_,Question.lienPoint,Reply.lienPoint,
       casesFor (applyLienDefinition "401.3"),fun x => congrArg (Option.map Reply.lienPoint) (resolve_by_cases (applyLienDefinition "401.3") x)⟩
  | .possessionAndSecurity =>
     ⟨"CA:107@RTC107.19961712",.possessionAndSecurity,_,_,Question.publicPossession,Reply.publicPossession,
       casesFor (possessionRule "107"),fun x => congrArg (Option.map Reply.publicPossession) (resolve_by_cases (possessionRule "107") x)⟩
  | .militaryUnit =>
     ⟨"CA:107.4@RTC107.4.20103271",.militaryUnit,_,_,Question.publicPossession,Reply.publicPossession,
       casesFor (possessionRule "107.4"),fun x => congrArg (Option.map Reply.publicPossession) (resolve_by_cases (possessionRule "107.4") x)⟩
  | .contractWarning =>
     ⟨"CA:107.6@RTC107.6.1996108714",.contractWarning,_,_,Question.publicPossession,Reply.publicPossession,
       casesFor (possessionRule "107.6"),fun x => congrArg (Option.map Reply.publicPossession) (resolve_by_cases (possessionRule "107.6") x)⟩
  | .leaseToOwner =>
     ⟨"CA:107.8@RTC107.8.199611691",.leaseToOwner,_,_,Question.publicPossession,Reply.publicPossession,
       casesFor (possessionRule "107.8"),fun x => congrArg (Option.map Reply.publicPossession) (resolve_by_cases (possessionRule "107.8") x)⟩
  | .publicTenancy =>
     ⟨"CA:107.10@RTC107.10.20237851",.publicTenancy,_,_,Question.publicPossession,Reply.publicPossession,
       casesFor (possessionRule "107.10"),fun x => congrArg (Option.map Reply.publicPossession) (resolve_by_cases (possessionRule "107.10") x)⟩
  | .oldGround =>
     ⟨"CA:107.1@RTC107.1.1970554",.oldGround,_,_,Question.leaseAssess,Reply.leaseAssess,
       casesFor (leaseValueRule "107.1"),fun x => congrArg (Option.map Reply.leaseAssess) (resolve_by_cases (leaseValueRule "107.1") x)⟩
  | .oilBefore =>
     ⟨"CA:107.2@RTC107.2.19671684",.oilBefore,_,_,Question.leaseAssess,Reply.leaseAssess,
       casesFor (leaseValueRule "107.2"),fun x => congrArg (Option.map Reply.leaseAssess) (resolve_by_cases (leaseValueRule "107.2") x)⟩
  | .oilLater =>
     ⟨"CA:107.3@RTC107.3.19671684",.oilLater,_,_,Question.leaseAssess,Reply.leaseAssess,
       casesFor (leaseValueRule "107.3"),fun x => congrArg (Option.map Reply.leaseAssess) (resolve_by_cases (leaseValueRule "107.3") x)⟩
  | .videoAccess =>
     ⟨"CA:107.7@RTC107.7.2008179197",.videoAccess,_,_,Question.leaseAssess,Reply.leaseAssess,
       casesFor (leaseValueRule "107.7"),fun x => congrArg (Option.map Reply.leaseAssess) (resolve_by_cases (leaseValueRule "107.7") x)⟩
  | .airportTermCap =>
     ⟨"CA:107.9@RTC107.9.1998851",.airportTermCap,_,_,Question.leaseAssess,Reply.leaseAssess,
       casesFor (leaseValueRule "107.9"),fun x => congrArg (Option.map Reply.leaseAssess) (resolve_by_cases (leaseValueRule "107.9") x)⟩
  | .boardActs =>
     ⟨"CA:155@RTC155.20034718",.boardActs,_,_,Question.hearingCalendar,Reply.hearingCalendar,
       casesFor (countyProceeding "155"),fun x => congrArg (Option.map Reply.hearingCalendar) (resolve_by_cases (countyProceeding "155") x)⟩
  | .controllerActs =>
     ⟨"CA:155.3@RTC155.3.19804116",.controllerActs,_,_,Question.hearingCalendar,Reply.hearingCalendar,
       casesFor (countyProceeding "155.3"),fun x => congrArg (Option.map Reply.hearingCalendar) (resolve_by_cases (countyProceeding "155.3") x)⟩
  | .countyMinimal =>
     ⟨"CA:155.20@RTC155.20.20244981",.countyMinimal,_,_,Question.hearingCalendar,Reply.hearingCalendar,
       casesFor (countyProceeding "155.20"),fun x => congrArg (Option.map Reply.hearingCalendar) (resolve_by_cases (countyProceeding "155.20") x)⟩
  | .postmarkWithin =>
     ⟨"CA:166@RTC166.1970748",.postmarkWithin,_,_,Question.hearingCalendar,Reply.hearingCalendar,
       casesFor (countyProceeding "166"),fun x => congrArg (Option.map Reply.hearingCalendar) (resolve_by_cases (countyProceeding "166") x)⟩
  | .burdenOnProof =>
     ⟨"CA:167@RTC167.20112201",.burdenOnProof,_,_,Question.hearingCalendar,Reply.hearingCalendar,
       casesFor (countyProceeding "167"),fun x => congrArg (Option.map Reply.hearingCalendar) (resolve_by_cases (countyProceeding "167") x)⟩
  | .collectorFacsimile =>
     ⟨"CA:168@RTC168.19824311",.collectorFacsimile,_,_,Question.hearingCalendar,Reply.hearingCalendar,
       casesFor (countyProceeding "168"),fun x => congrArg (Option.map Reply.hearingCalendar) (resolve_by_cases (countyProceeding "168") x)⟩
  | .digitalBOE =>
     ⟨"CA:168.1@RTC168.1.20242171",.digitalBOE,_,_,Question.hearingCalendar,Reply.hearingCalendar,
       casesFor (countyProceeding "168.1"),fun x => congrArg (Option.map Reply.hearingCalendar) (resolve_by_cases (countyProceeding "168.1") x)⟩
  | .alternateClerk =>
     ⟨"CA:168.5@RTC168.5.19999418",.alternateClerk,_,_,Question.hearingCalendar,Reply.hearingCalendar,
       casesFor (countyProceeding "168.5"),fun x => congrArg (Option.map Reply.hearingCalendar) (resolve_by_cases (countyProceeding "168.5") x)⟩
  | .abbreviate =>
     ⟨"CA:156@RTC156.1967609",.abbreviate,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "156"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "156") x)⟩
  | .saleAuthority =>
     ⟨"CA:158@RTC158.1939154",.saleAuthority,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "158"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "158") x)⟩
  | .titleCollector =>
     ⟨"CA:160@RTC160.198614207",.titleCollector,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "160"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "160") x)⟩
  | .photoFee =>
     ⟨"CA:162@RTC162.20112071",.photoFee,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "162"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "162") x)⟩
  | .paidCertificate =>
     ⟨"CA:162.1@RTC162.1.20112072",.paidCertificate,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "162.1"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "162.1") x)⟩
  | .taxAgencyRecording =>
     ⟨"CA:162.5@RTC162.5.1957155",.taxAgencyRecording,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "162.5"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "162.5") x)⟩
  | .bondLienReport =>
     ⟨"CA:163@RTC163.19955274",.bondLienReport,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "163"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "163") x)⟩
  | .noncountyTitle =>
     ⟨"CA:163.5@RTC163.5.1957155",.noncountyTitle,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "163.5"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "163.5") x)⟩
  | .sharedAudit =>
     ⟨"CA:164@RTC164.19571565",.sharedAudit,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "164"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "164") x)⟩
  | .uniformAppraisal =>
     ⟨"CA:169@RTC169.19933871",.uniformAppraisal,_,_,Question.realRegistry,Reply.realRegistry,
       casesFor (recording "169"),fun x => congrArg (Option.map Reply.realRegistry) (resolve_by_cases (recording "169") x)⟩
  | .stormCounty =>
     ⟨"CA:181@RTC181.200277511",.stormCounty,_,_,Question.stormClaim,Reply.stormClaim,
       casesFor (affectedYear "181"),fun x => congrArg (Option.map Reply.stormClaim) (resolve_by_cases (affectedYear "181") x)⟩
  | .stormSecond =>
     ⟨"CA:185@RTC185.198611104",.stormSecond,_,_,Question.stormClaim,Reply.stormClaim,
       casesFor (affectedYear "185"),fun x => congrArg (Option.map Reply.stormClaim) (resolve_by_cases (affectedYear "185") x)⟩
  | .quakeProperty =>
     ⟨"CA:197@RTC197.200277513",.quakeProperty,_,_,Question.stormClaim,Reply.stormClaim,
       casesFor (affectedYear "197"),fun x => congrArg (Option.map Reply.stormClaim) (resolve_by_cases (affectedYear "197") x)⟩
  | .quakeFirst =>
     ⟨"CA:197.1@RTC197.1.1989166",.quakeFirst,_,_,Question.stormClaim,Reply.stormClaim,
       casesFor (affectedYear "197.1"),fun x => congrArg (Option.map Reply.stormClaim) (resolve_by_cases (affectedYear "197.1") x)⟩
  | .quakeSupplement =>
     ⟨"CA:197.9@RTC197.9.19891611",.quakeSupplement,_,_,Question.stormClaim,Reply.stormClaim,
       casesFor (affectedYear "197.9"),fun x => congrArg (Option.map Reply.stormClaim) (resolve_by_cases (affectedYear "197.9") x)⟩
  | .temporaryPause =>
     ⟨"CA:198.1@RTC198.1.19891612",.temporaryPause,_,_,Question.stormClaim,Reply.stormClaim,
       casesFor (affectedYear "198.1"),fun x => congrArg (Option.map Reply.stormClaim) (resolve_by_cases (affectedYear "198.1") x)⟩
  | .oldDelinquent =>
     ⟨"CA:182@RTC182.198611103",.oldDelinquent,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "182"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "182") x)⟩
  | .reportSupplement86 =>
     ⟨"CA:182.5@RTC182.5.1986163",.reportSupplement86,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "182.5"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "182.5") x)⟩
  | .averageDelinquency =>
     ⟨"CA:183@RTC183.1986163",.averageDelinquency,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "183"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "183") x)⟩
  | .certifiedAmount86 =>
     ⟨"CA:184@RTC184.1986163",.certifiedAmount86,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "184"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "184") x)⟩
  | .stormRemit =>
     ⟨"CA:187@RTC187.1986163",.stormRemit,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "187"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "187") x)⟩
  | .stormExtra =>
     ⟨"CA:187.5@RTC187.5.1986163",.stormExtra,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "187.5"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "187.5") x)⟩
  | .stormAudit =>
     ⟨"CA:188@RTC188.198611105",.stormAudit,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "188"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "188") x)⟩
  | .stormReview =>
     ⟨"CA:188.5@RTC188.5.1986163",.stormReview,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "188.5"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "188.5") x)⟩
  | .notifyOwners =>
     ⟨"CA:189@RTC189.1986163",.notifyOwners,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "189"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "189") x)⟩
  | .reportFirst89 =>
     ⟨"CA:197.2@RTC197.2.1989167",.reportFirst89,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "197.2"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "197.2") x)⟩
  | .reportSupplement89 =>
     ⟨"CA:197.3@RTC197.3.1989168",.reportSupplement89,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "197.3"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "197.3") x)⟩
  | .certifiedAmount89 =>
     ⟨"CA:197.4@RTC197.4.198761",.certifiedAmount89,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "197.4"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "197.4") x)⟩
  | .quakeRemit =>
     ⟨"CA:197.5@RTC197.5.1989169",.quakeRemit,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "197.5"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "197.5") x)⟩
  | .quakeExtra =>
     ⟨"CA:197.6@RTC197.6.19891610",.quakeExtra,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "197.6"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "197.6") x)⟩
  | .quakeAudit =>
     ⟨"CA:197.8@RTC197.8.198761",.quakeAudit,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "197.8"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "197.8") x)⟩
  | .quakeReview =>
     ⟨"CA:198@RTC198.198761",.quakeReview,_,_,Question.countyDisaster,Reply.countyDisaster,
       casesFor (accountsForDisaster "198"),fun x => congrArg (Option.map Reply.countyDisaster) (resolve_by_cases (accountsForDisaster "198") x)⟩
  | .usOrConnected =>
     ⟨"US:872",.usOrConnected,_,_,Question.alienAmounts,Reply.alienAmounts,
       casesFor (benefitRule "US:872"),fun x => congrArg (Option.map Reply.alienAmounts) (resolve_by_cases (benefitRule "US:872") x)⟩
  | .eciDeductions =>
     ⟨"US:873",.eciDeductions,_,_,Question.alienAmounts,Reply.alienAmounts,
       casesFor (benefitRule "US:873"),fun x => congrArg (Option.map Reply.alienAmounts) (resolve_by_cases (benefitRule "US:873") x)⟩
  | .nraReturns =>
     ⟨"US:874",.nraReturns,_,_,Question.alienAmounts,Reply.alienAmounts,
       casesFor (benefitRule "US:874"),fun x => congrArg (Option.map Reply.alienAmounts) (resolve_by_cases (benefitRule "US:874") x)⟩
  | .deemedTrade =>
     ⟨"US:875",.deemedTrade,_,_,Question.alienAmounts,Reply.alienAmounts,
       casesFor (benefitRule "US:875"),fun x => congrArg (Option.map Reply.alienAmounts) (resolve_by_cases (benefitRule "US:875") x)⟩
  | .lastFiscalYear =>
     ⟨"US:31",.lastFiscalYear,_,_,Question.alienAmounts,Reply.alienAmounts,
       casesFor (benefitRule "US:31"),fun x => congrArg (Option.map Reply.alienAmounts) (resolve_by_cases (benefitRule "US:31") x)⟩
  | .twoFuelRoutes =>
     ⟨"US:34",.twoFuelRoutes,_,_,Question.alienAmounts,Reply.alienAmounts,
       casesFor (benefitRule "US:34"),fun x => congrArg (Option.map Reply.alienAmounts) (resolve_by_cases (benefitRule "US:34") x)⟩
  | .creditForTax =>
     ⟨"US:27",.creditForTax,_,_,Question.alienAmounts,Reply.alienAmounts,
       casesFor (benefitRule "US:27"),fun x => congrArg (Option.map Reply.alienAmounts) (resolve_by_cases (benefitRule "US:27") x)⟩
  | .alienForeignCredit =>
     ⟨"US:906",.alienForeignCredit,_,_,Question.alienAmounts,Reply.alienAmounts,
       casesFor (benefitRule "US:906"),fun x => congrArg (Option.map Reply.alienAmounts) (resolve_by_cases (benefitRule "US:906") x)⟩
  | .partnerPayments =>
     ⟨"US:1446",.partnerPayments,_,_,Question.partnerRealty,Reply.partnerRealty,
       casesFor (interestsPaid "US:1446"),fun x => congrArg (Option.map Reply.partnerRealty) (resolve_by_cases (interestsPaid "US:1446") x)⟩
  | .foreignPartner =>
     ⟨"CA:18666@RTC18666.202623631",.foreignPartner,_,_,Question.partnerRealty,Reply.partnerRealty,
       casesFor (interestsPaid "18666"),fun x => congrArg (Option.map Reply.partnerRealty) (resolve_by_cases (interestsPaid "18666") x)⟩
  | .alienPayee =>
     ⟨"US:1441",.alienPayee,_,_,Question.paymentsAbroad,Reply.paymentsAbroad,
       casesFor (foreignSourceRule "US:1441"),fun x => congrArg (Option.map Reply.paymentsAbroad) (resolve_by_cases (foreignSourceRule "US:1441") x)⟩
  | .foreignEntity =>
     ⟨"US:1442",.foreignEntity,_,_,Question.paymentsAbroad,Reply.paymentsAbroad,
       casesFor (foreignSourceRule "US:1442"),fun x => congrArg (Option.map Reply.paymentsAbroad) (resolve_by_cases (foreignSourceRule "US:1442") x)⟩
  | .foreignExempt =>
     ⟨"US:1443",.foreignExempt,_,_,Question.paymentsAbroad,Reply.paymentsAbroad,
       casesFor (foreignSourceRule "US:1443"),fun x => congrArg (Option.map Reply.paymentsAbroad) (resolve_by_cases (foreignSourceRule "US:1443") x)⟩
  | .virginLimit =>
     ⟨"US:1444",.virginLimit,_,_,Question.paymentsAbroad,Reply.paymentsAbroad,
       casesFor (foreignSourceRule "US:1444"),fun x => congrArg (Option.map Reply.paymentsAbroad) (resolve_by_cases (foreignSourceRule "US:1444") x)⟩
  | .corporateNEC =>
     ⟨"US:881",.corporateNEC,_,_,Question.paymentsAbroad,Reply.paymentsAbroad,
       casesFor (foreignSourceRule "US:881"),fun x => congrArg (Option.map Reply.paymentsAbroad) (resolve_by_cases (foreignSourceRule "US:881") x)⟩
  | .cargoGross =>
     ⟨"US:887",.cargoGross,_,_,Question.paymentsAbroad,Reply.paymentsAbroad,
       casesFor (foreignSourceRule "US:887"),fun x => congrArg (Option.map Reply.paymentsAbroad) (resolve_by_cases (foreignSourceRule "US:887") x)⟩
  | .alienInPossession =>
     ⟨"US:876",.alienInPossession,_,_,Question.territoryTax,Reply.territoryTax,
       casesFor (islandOutcomes "US:876"),fun x => congrArg (Option.map Reply.territoryTax) (resolve_by_cases (islandOutcomes "US:876") x)⟩
  | .specifiedIsland =>
     ⟨"US:931",.specifiedIsland,_,_,Question.territoryTax,Reply.territoryTax,
       casesFor (islandOutcomes "US:931"),fun x => congrArg (Option.map Reply.territoryTax) (resolve_by_cases (islandOutcomes "US:931") x)⟩
  | .puertoDeparture =>
     ⟨"US:933",.puertoDeparture,_,_,Question.territoryTax,Reply.territoryTax,
       casesFor (islandOutcomes "US:933"),fun x => congrArg (Option.map Reply.territoryTax) (resolve_by_cases (islandOutcomes "US:933") x)⟩
  | .territoryTests =>
     ⟨"US:937",.territoryTests,_,_,Question.territoryTax,Reply.territoryTax,
       casesFor (islandOutcomes "US:937"),fun x => congrArg (Option.map Reply.territoryTax) (resolve_by_cases (islandOutcomes "US:937") x)⟩
  | .virginPayment =>
     ⟨"US:932",.virginPayment,_,_,Question.territoryTax,Reply.territoryTax,
       casesFor (islandOutcomes "US:932"),fun x => congrArg (Option.map Reply.territoryTax) (resolve_by_cases (islandOutcomes "US:932") x)⟩
  | .viTaxRestriction =>
     ⟨"US:934",.viTaxRestriction,_,_,Question.territoryTax,Reply.territoryTax,
       casesFor (islandOutcomes "US:934"),fun x => congrArg (Option.map Reply.territoryTax) (resolve_by_cases (islandOutcomes "US:934") x)⟩
  | .treasuryTransfer =>
     ⟨"US:7654",.treasuryTransfer,_,_,Question.territoryTax,Reply.territoryTax,
       casesFor (islandOutcomes "US:7654"),fun x => congrArg (Option.map Reply.territoryTax) (resolve_by_cases (islandOutcomes "US:7654") x)⟩
  | .islandNoticeFailure =>
     ⟨"US:6688",.islandNoticeFailure,_,_,Question.territoryTax,Reply.territoryTax,
       casesFor (islandOutcomes "US:6688"),fun x => congrArg (Option.map Reply.territoryTax) (resolve_by_cases (islandOutcomes "US:6688") x)⟩
  | .mortgageReceipt =>
     ⟨"US:6050H",.mortgageReceipt,_,_,Question.mortgageNotice,Reply.mortgageNotice,
       casesFor (mortgageNotice "US:6050H"),fun x => congrArg (Option.map Reply.mortgageNotice) (resolve_by_cases (mortgageNotice "US:6050H") x)⟩
  | .copyOfMortgage =>
     ⟨"CA:18631@RTC18631.20101442",.copyOfMortgage,_,_,Question.mortgageNotice,Reply.mortgageNotice,
       casesFor (mortgageNotice "18631"),fun x => congrArg (Option.map Reply.mortgageNotice) (resolve_by_cases (mortgageNotice "18631") x)⟩
  | .abandonSecurity =>
     ⟨"US:6050J",.abandonSecurity,_,_,Question.borrowingEvent,Reply.borrowingEvent,
       casesFor (debtNotice "US:6050J"),fun x => congrArg (Option.map Reply.borrowingEvent) (resolve_by_cases (debtNotice "US:6050J") x)⟩
  | .releaseLoan =>
     ⟨"US:6050P",.releaseLoan,_,_,Question.borrowingEvent,Reply.borrowingEvent,
       casesFor (debtNotice "US:6050P"),fun x => congrArg (Option.map Reply.borrowingEvent) (resolve_by_cases (debtNotice "US:6050P") x)⟩
  | .toAnotherBroker =>
     ⟨"US:6045A",.toAnotherBroker,_,_,Question.basisMessages,Reply.basisMessages,
       casesFor (securitiesFiling "US:6045A"),fun x => congrArg (Option.map Reply.basisMessages) (resolve_by_cases (securitiesFiling "US:6045A") x)⟩
  | .issuerNotification =>
     ⟨"US:6045B",.issuerNotification,_,_,Question.basisMessages,Reply.basisMessages,
       casesFor (securitiesFiling "US:6045B"),fun x => congrArg (Option.map Reply.basisMessages) (resolve_by_cases (securitiesFiling "US:6045B") x)⟩

variable (sources : RealtyFocus → Paragraphs.Page)
def sourceKeys := LocalCases.keys sources checkedItems
def localCertificates (src : allBound sectionPlan sources) :=
     checkedItems.map (LocalCases.certify sectionPlan sources src)
theorem local_sections_complete (src : allBound sectionPlan sources) :
     Whole.complete (sourceKeys sources) (localCertificates sources src) 2025 :=
    LocalCases.table_complete _ _ _ src (by intro h; cases h)
end TaxLaw.RealEstateLaw

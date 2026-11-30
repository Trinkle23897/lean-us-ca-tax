import TaxLaw.SeparateIncomeBranches
namespace TaxLaw.EntityIncomeLaw
open Lean
open LocalCases (LocalRule allBound)

inductive EntityFocus where
  | agricultural | benefitOrder | cemetery | nonprofit | league
  | civic | social | titleCompany | veba | teachers
  | apostolic | orders | supplemental | selfEmployed | fundedPension
  | financeAid | conversion | military | titleTrust | pooled
  | creditUnion | publicBank | chargeCA | feederUS | feederCA
  | conversionUS | conversionCA | providerRole | educational | churchCA
  | housingState | housing | otherExcise | counsel | remaining
  | activityUS | activityCA | lossOfPowers | mayTerminate | reinstatePowers
  | reinstateStatus | persons | due109 | additional | instrument
  | game | transactions | cutoffs | notification | reapplication
  | terminateCA | activityLimits | annualExcise | legislature | fundUS
  | fundState | redemptions | extraAssessment | estateRedemption | portfolioTransfer
  | overseasAcquirer | boundToElection | insurerIncome | earlierBankRule | transitionPeriod
  | insurerTransfer | insolvency | waterCompany | limitedCredits | limitedOffset
  | liquidationExchange | liquidateParent | liquidationAssets | liquidatingGain | otherPeriod
  | otherPeriodCA | reassign | reassignCA | corporateAdjustCA | formerAccounts
  | familyCorporation | feesOnCard | incomeTiming | weatherSold | deferredSale
  | nondealer | installmentBusiness | compensation | ceasesTax | restoration
  | bondIncreases | bondGrowthCA | periodicalReceipts | deferredReceipts | annualDues
  | returnedSales | publisherReturns | patentDamages | priorDamages | claytonDamages
  | monthPart | ricQualification | stateFundTax | ricDeadline | reitDeadline
  | subchapterM | foreignPass | eligibleBonds | fundPayments | trustDates
  | federalTrust | foreclosed | trustStatus | ascertainOwnership | trustIncome
  | stateRealtyTax | minimumRemic | minimumLegacy | startupContribution | olderReference
  | excessBearing | regularDebt | prohibitedSales | charitableUS | laundry
  | chargeUS | creditUS | debtCA | agReports | benefitNotice
  | bargained | instrumentUS | instrumentCA | publicUS | publicCA
  | stateBar | collegeUS | collegeState | annualState | siloUS
  | siloCA | regularBooks | regularBooksCA | periodChange | nuclearFund
  | plantContributions | settlementFund | civilFund
  deriving DecidableEq

def checkedItems : List EntityFocus :=
  [.agricultural,.benefitOrder,.cemetery,.nonprofit,.league,
   .civic,.social,.titleCompany,.veba,.teachers,
   .apostolic,.orders,.supplemental,.selfEmployed,.fundedPension,
   .financeAid,.conversion,.military,.titleTrust,.pooled,
   .creditUnion,.publicBank,.chargeCA,.feederUS,.feederCA,
   .conversionUS,.conversionCA,.providerRole,.educational,.churchCA,
   .housingState,.housing,.otherExcise,.counsel,.remaining,
   .activityUS,.activityCA,.lossOfPowers,.mayTerminate,.reinstatePowers,
   .reinstateStatus,.persons,.due109,.additional,.instrument,
   .game,.transactions,.cutoffs,.notification,.reapplication,
   .terminateCA,.activityLimits,.annualExcise,.legislature,.fundUS,
   .fundState,.redemptions,.extraAssessment,.estateRedemption,.portfolioTransfer,
   .overseasAcquirer,.boundToElection,.insurerIncome,.earlierBankRule,.transitionPeriod,
   .insurerTransfer,.insolvency,.waterCompany,.limitedCredits,.limitedOffset,
   .liquidationExchange,.liquidateParent,.liquidationAssets,.liquidatingGain,.otherPeriod,
   .otherPeriodCA,.reassign,.reassignCA,.corporateAdjustCA,.formerAccounts,
   .familyCorporation,.feesOnCard,.incomeTiming,.weatherSold,.deferredSale,
   .nondealer,.installmentBusiness,.compensation,.ceasesTax,.restoration,
   .bondIncreases,.bondGrowthCA,.periodicalReceipts,.deferredReceipts,.annualDues,
   .returnedSales,.publisherReturns,.patentDamages,.priorDamages,.claytonDamages,
   .monthPart,.ricQualification,.stateFundTax,.ricDeadline,.reitDeadline,
   .subchapterM,.foreignPass,.eligibleBonds,.fundPayments,.trustDates,
   .federalTrust,.foreclosed,.trustStatus,.ascertainOwnership,.trustIncome,
   .stateRealtyTax,.minimumRemic,.minimumLegacy,.startupContribution,.olderReference,
   .excessBearing,.regularDebt,.prohibitedSales,.charitableUS,.laundry,
   .chargeUS,.creditUS,.debtCA,.agReports,.benefitNotice,
   .bargained,.instrumentUS,.instrumentCA,.publicUS,.publicCA,
   .stateBar,.collegeUS,.collegeState,.annualState,.siloUS,
   .siloCA,.regularBooks,.regularBooksCA,.periodChange,.nuclearFund,
   .plantContributions,.settlementFund,.civilFund]

def sectionPlan : EntityFocus → LocalRule library
  | .agricultural =>
     ⟨"CA:23701a@RTC23701a.200086291",.agricultural,_,_,Question.member,Reply.member,
       branchesMember 5,fun x => congrArg (Option.map Reply.member) (decideMember 5 x)⟩
  | .benefitOrder =>
     ⟨"CA:23701b@RTC23701b.20002522",.benefitOrder,_,_,Question.member,Reply.member,
       branchesMember 8,fun x => congrArg (Option.map Reply.member) (decideMember 8 x)⟩
  | .cemetery =>
     ⟨"CA:23701c@RTC23701c.20002524",.cemetery,_,_,Question.member,Reply.member,
       branchesMember 13,fun x => congrArg (Option.map Reply.member) (decideMember 13 x)⟩
  | .nonprofit =>
     ⟨"CA:23701d@RTC23701d.20135365",.nonprofit,_,_,Question.member,Reply.member,
       branchesMember 3,fun x => congrArg (Option.map Reply.member) (decideMember 3 x)⟩
  | .league =>
     ⟨"CA:23701e@RTC23701e.20002526",.league,_,_,Question.member,Reply.member,
       branchesMember 6,fun x => congrArg (Option.map Reply.member) (decideMember 6 x)⟩
  | .civic =>
     ⟨"CA:23701f@RTC23701f.20002528",.civic,_,_,Question.member,Reply.member,
       branchesMember 4,fun x => congrArg (Option.map Reply.member) (decideMember 4 x)⟩
  | .social =>
     ⟨"CA:23701g@RTC23701g.200025210",.social,_,_,Question.member,Reply.member,
       branchesMember 7,fun x => congrArg (Option.map Reply.member) (decideMember 7 x)⟩
  | .titleCompany =>
     ⟨"CA:23701h@RTC23701h.20036337",.titleCompany,_,_,Question.member,Reply.member,
       branchesMember 2,fun x => congrArg (Option.map Reply.member) (decideMember 2 x)⟩
  | .veba =>
     ⟨"CA:23701i@RTC23701i.201535929",.veba,_,_,Question.member,Reply.member,
       branchesMember 9,fun x => congrArg (Option.map Reply.member) (decideMember 9 x)⟩
  | .teachers =>
     ⟨"CA:23701j@RTC23701j.200025214",.teachers,_,_,Question.member,Reply.member,
       branchesMember 11,fun x => congrArg (Option.map Reply.member) (decideMember 11 x)⟩
  | .apostolic =>
     ⟨"CA:23701k@RTC23701k.1951343",.apostolic,_,_,Question.member,Reply.member,
       branchesMember 101,fun x => congrArg (Option.map Reply.member) (decideMember 101 x)⟩
  | .orders =>
     ⟨"CA:23701l@RTC23701l.200025216",.orders,_,_,Question.member,Reply.member,
       branchesMember 10,fun x => congrArg (Option.map Reply.member) (decideMember 10 x)⟩
  | .supplemental =>
     ⟨"CA:23701n@RTC23701n.200025218",.supplemental,_,_,Question.member,Reply.member,
       branchesMember 17,fun x => congrArg (Option.map Reply.member) (decideMember 17 x)⟩
  | .selfEmployed =>
     ⟨"CA:23701p@RTC23701p.19671709",.selfEmployed,_,_,Question.member,Reply.member,
       branchesMember 102,fun x => congrArg (Option.map Reply.member) (decideMember 102 x)⟩
  | .fundedPension =>
     ⟨"CA:23701s@RTC23701s.200569153",.fundedPension,_,_,Question.member,Reply.member,
       branchesMember 18,fun x => congrArg (Option.map Reply.member) (decideMember 18 x)⟩
  | .financeAid =>
     ⟨"CA:23701u@RTC23701u.198714811",.financeAid,_,_,Question.member,Reply.member,
       branchesMember 105,fun x => congrArg (Option.map Reply.member) (decideMember 105 x)⟩
  | .conversion =>
     ⟨"CA:23701v@RTC23701v.199012704",.conversion,_,_,Question.member,Reply.member,
       branchesMember 103,fun x => congrArg (Option.map Reply.member) (decideMember 103 x)⟩
  | .military =>
     ⟨"CA:23701w@RTC23701w.200569154",.military,_,_,Question.member,Reply.member,
       branchesMember 19,fun x => congrArg (Option.map Reply.member) (decideMember 19 x)⟩
  | .titleTrust =>
     ⟨"CA:23701x@RTC23701x.20036338",.titleTrust,_,_,Question.member,Reply.member,
       branchesMember 25,fun x => congrArg (Option.map Reply.member) (decideMember 25 x)⟩
  | .pooled =>
     ⟨"CA:23701z@RTC23701z.199695441.1",.pooled,_,_,Question.member,Reply.member,
       branchesMember 104,fun x => congrArg (Option.map Reply.member) (decideMember 104 x)⟩
  | .creditUnion =>
     ⟨"CA:23701y@RTC23701y.19996751",.creditUnion,_,_,Question.institution,Reply.institution,
       branchesInstitution false,fun x => congrArg (Option.map Reply.institution) (decideInstitution false x)⟩
  | .publicBank =>
     ⟨"CA:23701aa@RTC23701aa.201944217",.publicBank,_,_,Question.institution,Reply.institution,
       branchesInstitution true,fun x => congrArg (Option.map Reply.institution) (decideInstitution true x)⟩
  | .chargeCA =>
     ⟨"CA:23731@RTC23731.200086296",.chargeCA,_,_,Question.stateRate,Reply.stateRate,
       branchesStateRate,fun x => congrArg (Option.map Reply.stateRate) (decideStateRate x)⟩
  | .feederUS =>
     ⟨"US:502",.feederUS,_,_,Question.feeder,Reply.feeder,
       branchesFeeder false,fun x => congrArg (Option.map Reply.feeder) (decideFeeder false x)⟩
  | .feederCA =>
     ⟨"CA:23702@RTC23702.200025222",.feederCA,_,_,Question.feeder,Reply.feeder,
       branchesFeeder true,fun x => congrArg (Option.map Reply.feeder) (decideFeeder true x)⟩
  | .conversionUS =>
     ⟨"US:504",.conversionUS,_,_,Question.welfare,Reply.welfare,
       branchesWelfare,fun x => congrArg (Option.map Reply.welfare) (decideWelfare x)⟩
  | .conversionCA =>
     ⟨"CA:23704.6@RTC23704.6.200025232",.conversionCA,_,_,Question.welfare,Reply.welfare,
       branchesWelfare,fun x => congrArg (Option.map Reply.welfare) (decideWelfare x)⟩
  | .providerRole =>
     ⟨"CA:23704.3@RTC23704.3.200025226",.providerRole,_,_,Question.provider,Reply.provider,
       branchesProvider,fun x => congrArg (Option.map Reply.provider) (decideProvider x)⟩
  | .educational =>
     ⟨"CA:23704.4@RTC23704.4.2007130227",.educational,_,_,Question.care,Reply.care,
       branchesCare,fun x => congrArg (Option.map Reply.care) (decideCare x)⟩
  | .churchCA =>
     ⟨"CA:23741@RTC23741.19813411",.churchCA,_,_,Question.lease,Reply.lease,
       branchesLease,fun x => congrArg (Option.map Reply.lease) (decideLease x)⟩
  | .housingState =>
     ⟨"CA:23701t@RTC23701t.200362291",.housingState,_,_,Question.association,Reply.association,
       branchesAssociation true,fun x => congrArg (Option.map Reply.association) (decideAssociation true x)⟩
  | .housing =>
     ⟨"US:528",.housing,_,_,Question.association,Reply.association,
       branchesAssociation false,fun x => congrArg (Option.map Reply.association) (decideAssociation false x)⟩
  | .otherExcise =>
     ⟨"US:4912",.otherExcise,_,_,Question.levy,Reply.levy,
       branchesLevy,fun x => congrArg (Option.map Reply.levy) (decideLevy x)⟩
  | .counsel =>
     ⟨"CA:23703.7@RTC23703.7.20101460",.counsel,_,_,Question.advice,Reply.advice,
       branchesAdvice,fun x => congrArg (Option.map Reply.advice) (decideAdvice x)⟩
  | .remaining =>
     ⟨"CA:23737@RTC23737.2000862100",.remaining,_,_,Question.holdings,Reply.holdings,
       branchesHoldings,fun x => congrArg (Option.map Reply.holdings) (decideHoldings x)⟩
  | .activityUS =>
     ⟨"US:513",.activityUS,_,_,Question.event,Reply.event,
       branchesEvent false,fun x => congrArg (Option.map Reply.event) (decideEvent false x)⟩
  | .activityCA =>
     ⟨"CA:23734@RTC23734.199387739",.activityCA,_,_,Question.event,Reply.event,
       branchesEvent true,fun x => congrArg (Option.map Reply.event) (decideEvent true x)⟩
  | .lossOfPowers =>
     ⟨"CA:23775@RTC23775.2000862104",.lossOfPowers,_,_,Question.power,Reply.power,
       branchesPower,fun x => congrArg (Option.map Reply.power) (decidePower x)⟩
  | .mayTerminate =>
     ⟨"CA:23777@RTC23777.2000862105",.mayTerminate,_,_,Question.revocation,Reply.revocation,
       branchesRevocation,fun x => congrArg (Option.map Reply.revocation) (decideRevocation x)⟩
  | .reinstatePowers =>
     ⟨"CA:23776@RTC23776.199998792",.reinstatePowers,_,_,Question.revivor,Reply.revivor,
       branchesRevivor,fun x => congrArg (Option.map Reply.revivor) (decideRevivor x)⟩
  | .reinstateStatus =>
     ⟨"CA:23778@RTC23778.2020596",.reinstateStatus,_,_,Question.restore,Reply.restore,
       branchesRestore,fun x => congrArg (Option.map Reply.restore) (decideRestore x)⟩
  | .persons =>
     ⟨"CA:23736@RTC23736.1961857",.persons,_,_,Question.scope,Reply.scope,
       branchesScope,fun x => congrArg (Option.map Reply.scope) (decideScope x)⟩
  | .due109 =>
     ⟨"CA:23771@RTC23771.2000862101",.due109,_,_,Question.filing,Reply.filing,
       branchesFiling,fun x => congrArg (Option.map Reply.filing) (decideFiling x)⟩
  | .additional =>
     ⟨"CA:23774@RTC23774.2000862103",.additional,_,_,Question.statement,Reply.statement,
       branchesStatement,fun x => congrArg (Option.map Reply.statement) (decideStatement x)⟩
  | .instrument =>
     ⟨"CA:23706@RTC23706.1985146187",.instrument,_,_,Question.location,Reply.location,
       branchesLocation,fun x => congrArg (Option.map Reply.location) (decideLocation x)⟩
  | .game =>
     ⟨"CA:23710@RTC23710.19881158",.game,_,_,Question.bingo,Reply.bingo,
       branchesBingo,fun x => congrArg (Option.map Reply.bingo) (decideBingo x)⟩
  | .transactions =>
     ⟨"CA:23736.1@RTC23736.1.2004183333",.transactions,_,_,Question.transaction,Reply.transaction,
       branchesTransaction,fun x => congrArg (Option.map Reply.transaction) (decideTransaction x)⟩
  | .cutoffs =>
     ⟨"CA:23736.2@RTC23736.2.1961857",.cutoffs,_,_,Question.conduct,Reply.conduct,
       branchesConduct,fun x => congrArg (Option.map Reply.conduct) (decideConduct x)⟩
  | .notification =>
     ⟨"CA:23736.3@RTC23736.3.200086298",.notification,_,_,Question.conduct,Reply.conduct,
       branchesConduct,fun x => congrArg (Option.map Reply.conduct) (decideConduct x)⟩
  | .reapplication =>
     ⟨"CA:23736.4@RTC23736.4.200086299",.reapplication,_,_,Question.conduct,Reply.conduct,
       branchesConduct,fun x => congrArg (Option.map Reply.conduct) (decideConduct x)⟩
  | .terminateCA =>
     ⟨"CA:23707@RTC23707.198348894",.terminateCA,_,_,Question.grantees,Reply.grantees,
       branchesGrantees,fun x => congrArg (Option.map Reply.grantees) (decideGrantees x)⟩
  | .activityLimits =>
     ⟨"CA:23704.5@RTC23704.5.200025230",.activityLimits,_,_,Question.elect,Reply.elect,
       branchesElect,fun x => congrArg (Option.map Reply.elect) (decideElect x)⟩
  | .annualExcise =>
     ⟨"US:4911",.annualExcise,_,_,Question.affiliate,Reply.affiliate,
       branchesAffiliate false,fun x => congrArg (Option.map Reply.affiliate) (decideAffiliate false x)⟩
  | .legislature =>
     ⟨"CA:23740@RTC23740.200025234",.legislature,_,_,Question.affiliate,Reply.affiliate,
       branchesAffiliate true,fun x => congrArg (Option.map Reply.affiliate) (decideAffiliate true x)⟩
  | .fundUS =>
     ⟨"US:527",.fundUS,_,_,Question.fund,Reply.fund,
       branchesFund false,fun x => congrArg (Option.map Reply.fund) (decideFund false x)⟩
  | .fundState =>
     ⟨"CA:23701r@RTC23701r.2020593",.fundState,_,_,Question.fund,Reply.fund,
       branchesFund true,fun x => congrArg (Option.map Reply.fund) (decideFund true x)⟩
  | .redemptions =>
     ⟨"US:302",.redemptions,_,_,Question.reopen,Reply.reopen,
       branchesReopen false,fun x => congrArg (Option.map Reply.reopen) (decideReopen false x)⟩
  | .extraAssessment =>
     ⟨"CA:24453@RTC24453.200154338",.extraAssessment,_,_,Question.reopen,Reply.reopen,
       branchesReopen true,fun x => congrArg (Option.map Reply.reopen) (decideReopen true x)⟩
  | .estateRedemption =>
     ⟨"US:303",.estateRedemption,_,_,Question.estate,Reply.estate,
       branchesEstate,fun x => congrArg (Option.map Reply.estate) (decideEstate x)⟩
  | .portfolioTransfer =>
     ⟨"US:304",.portfolioTransfer,_,_,Question.overseas,Reply.overseas,
       branchesOverseas false,fun x => congrArg (Option.map Reply.overseas) (decideOverseas false x)⟩
  | .overseasAcquirer =>
     ⟨"CA:24454@RTC24454.201535935",.overseasAcquirer,_,_,Question.overseas,Reply.overseas,
       branchesOverseas true,fun x => congrArg (Option.map Reply.overseas) (decideOverseas true x)⟩
  | .boundToElection =>
     ⟨"CA:24451.1@RTC24451.1.20193928",.boundToElection,_,_,Question.follows,Reply.follows,
       branchesFollows,fun x => congrArg (Option.map Reply.follows) (decideFollows x)⟩
  | .insurerIncome =>
     ⟨"CA:24455@RTC24455.201376190",.insurerIncome,_,_,Question.captive,Reply.captive,
       branchesCaptive,fun x => congrArg (Option.map Reply.captive) (decideCaptive x)⟩
  | .earlierBankRule =>
     ⟨"CA:24458@RTC24458.20094011",.earlierBankRule,_,_,Question.disregard,Reply.disregard,
       branchesDisregard,fun x => congrArg (Option.map Reply.disregard) (decideDisregard x)⟩
  | .transitionPeriod =>
     ⟨"CA:24461@RTC24461.199111782",.transitionPeriod,_,_,Question.liquidationLaw,Reply.liquidationLaw,
       branchesLiquidationLaw,fun x => congrArg (Option.map Reply.liquidationLaw) (decideLiquidationLaw x)⟩
  | .insurerTransfer =>
     ⟨"CA:24465@RTC24465.2025231107",.insurerTransfer,_,_,Question.parentInsurer,Reply.parentInsurer,
       branchesParentInsurer,fun x => congrArg (Option.map Reply.parentInsurer) (decideParentInsurer x)⟩
  | .insolvency =>
     ⟨"CA:24472@RTC24472.200154339",.insolvency,_,_,Question.discharge,Reply.discharge,
       branchesDischarge,fun x => congrArg (Option.map Reply.discharge) (decideDischarge x)⟩
  | .waterCompany =>
     ⟨"CA:24473@RTC24473.200211081",.waterCompany,_,_,Question.district,Reply.district,
       branchesDistrict,fun x => congrArg (Option.map Reply.district) (decideDistrict x)⟩
  | .limitedCredits =>
     ⟨"CA:24481@RTC24481.199111782",.limitedCredits,_,_,Question.whichCredit,Reply.whichCredit,
       branchesWhichCredit,fun x => congrArg (Option.map Reply.whichCredit) (decideWhichCredit x)⟩
  | .limitedOffset =>
     ⟨"US:384",.limitedOffset,_,_,Question.separate,Reply.separate,
       branchesSeparate,fun x => congrArg (Option.map Reply.separate) (decideSeparate x)⟩
  | .liquidationExchange =>
     ⟨"US:331",.liquidationExchange,_,_,Question.shareholder,Reply.shareholder,
       branchesShareholder,fun x => congrArg (Option.map Reply.shareholder) (decideShareholder x)⟩
  | .liquidateParent =>
     ⟨"US:332",.liquidateParent,_,_,Question.shareholder,Reply.shareholder,
       branchesShareholder,fun x => congrArg (Option.map Reply.shareholder) (decideShareholder x)⟩
  | .liquidationAssets =>
     ⟨"US:334",.liquidationAssets,_,_,Question.assetBasis,Reply.assetBasis,
       branchesAssetBasis,fun x => congrArg (Option.map Reply.assetBasis) (decideAssetBasis x)⟩
  | .liquidatingGain =>
     ⟨"US:336",.liquidatingGain,_,_,Question.issuer,Reply.issuer,
       branchesIssuer,fun x => congrArg (Option.map Reply.issuer) (decideIssuer x)⟩
  | .otherPeriod =>
     ⟨"US:444",.otherPeriod,_,_,Question.yearChoice,Reply.yearChoice,
       branchesYearChoice false,fun x => congrArg (Option.map Reply.yearChoice) (decideYearChoice false x)⟩
  | .otherPeriodCA =>
     ⟨"CA:24637@RTC24637.2000862180",.otherPeriodCA,_,_,Question.yearChoice,Reply.yearChoice,
       branchesYearChoice true,fun x => congrArg (Option.map Reply.yearChoice) (decideYearChoice true x)⟩
  | .reassign =>
     ⟨"US:482",.reassign,_,_,Question.allocate,Reply.allocate,
       branchesAllocate false,fun x => congrArg (Option.map Reply.allocate) (decideAllocate false x)⟩
  | .reassignCA =>
     ⟨"CA:24725@RTC24725.1992129535",.reassignCA,_,_,Question.allocate,Reply.allocate,
       branchesAllocate true,fun x => congrArg (Option.map Reply.allocate) (decideAllocate true x)⟩
  | .corporateAdjustCA =>
     ⟨"CA:24721@RTC24721.2025231115",.corporateAdjustCA,_,_,Question.conversion,Reply.conversion,
       branchesConversion,fun x => congrArg (Option.map Reply.conversion) (decideConversion x)⟩
  | .formerAccounts =>
     ⟨"CA:24685@RTC24685.2000862190",.formerAccounts,_,_,Question.adjustment,Reply.adjustment,
       branchesAdjustment,fun x => congrArg (Option.map Reply.adjustment) (decideAdjustment x)⟩
  | .familyCorporation =>
     ⟨"CA:24652.5@RTC24652.5.199832289",.familyCorporation,_,_,Question.farmAccount,Reply.farmAccount,
       branchesFarmAccount,fun x => congrArg (Option.map Reply.farmAccount) (decideFarmAccount x)⟩
  | .feesOnCard =>
     ⟨"CA:24661.4@RTC24661.4.2025231110",.feesOnCard,_,_,Question.cardPriority,Reply.cardPriority,
       branchesCardPriority,fun x => congrArg (Option.map Reply.cardPriority) (decideCardPriority x)⟩
  | .incomeTiming =>
     ⟨"US:451",.incomeTiming,_,_,Question.weatherTiming,Reply.weatherTiming,
       branchesWeatherTiming false,fun x => congrArg (Option.map Reply.weatherTiming) (decideWeatherTiming false x)⟩
  | .weatherSold =>
     ⟨"CA:24661.5@RTC24661.5.2025231111",.weatherSold,_,_,Question.weatherTiming,Reply.weatherTiming,
       branchesWeatherTiming true,fun x => congrArg (Option.map Reply.weatherTiming) (decideWeatherTiming true x)⟩
  | .deferredSale =>
     ⟨"US:453",.deferredSale,_,_,Question.initial,Reply.initial,
       branchesInitial,fun x => congrArg (Option.map Reply.initial) (decideInitial x)⟩
  | .nondealer =>
     ⟨"US:453A",.nondealer,_,_,Question.interestDue,Reply.interestDue,
       branchesInterestDue false,fun x => congrArg (Option.map Reply.interestDue) (decideInterestDue false x)⟩
  | .installmentBusiness =>
     ⟨"CA:24667@RTC24667.200280719",.installmentBusiness,_,_,Question.interestDue,Reply.interestDue,
       branchesInterestDue true,fun x => congrArg (Option.map Reply.interestDue) (decideInterestDue true x)⟩
  | .compensation =>
     ⟨"CA:24668.1@RTC24668.1.198213684",.compensation,_,_,Question.condemned,Reply.condemned,
       branchesCondemned,fun x => congrArg (Option.map Reply.condemned) (decideCondemned x)⟩
  | .ceasesTax =>
     ⟨"CA:24672@RTC24672.199695251",.ceasesTax,_,_,Question.exitState,Reply.exitState,
       branchesExitState,fun x => congrArg (Option.map Reply.exitState) (decideExitState x)⟩
  | .restoration =>
     ⟨"US:468",.restoration,_,_,Question.mine,Reply.mine,
       branchesMine,fun x => congrArg (Option.map Reply.mine) (decideMine x)⟩
  | .bondIncreases =>
     ⟨"US:454",.bondIncreases,_,_,Question.shortBond,Reply.shortBond,
       branchesShortBond,fun x => congrArg (Option.map Reply.shortBond) (decideShortBond x)⟩
  | .bondGrowthCA =>
     ⟨"CA:24674@RTC24674.2000862184",.bondGrowthCA,_,_,Question.shortBond,Reply.shortBond,
       branchesShortBond,fun x => congrArg (Option.map Reply.shortBond) (decideShortBond x)⟩
  | .periodicalReceipts =>
     ⟨"US:455",.periodicalReceipts,_,_,Question.prepaid,Reply.prepaid,
       branchesPrepaid false,fun x => congrArg (Option.map Reply.prepaid) (decidePrepaid false x)⟩
  | .deferredReceipts =>
     ⟨"CA:24676@RTC24676.2000862186",.deferredReceipts,_,_,Question.prepaid,Reply.prepaid,
       branchesPrepaid true,fun x => congrArg (Option.map Reply.prepaid) (decidePrepaid true x)⟩
  | .annualDues =>
     ⟨"US:456",.annualDues,_,_,Question.pastDues,Reply.pastDues,
       branchesPastDues,fun x => congrArg (Option.map Reply.pastDues) (decidePastDues x)⟩
  | .returnedSales =>
     ⟨"US:458",.returnedSales,_,_,Question.priceChange,Reply.priceChange,
       branchesPriceChange,fun x => congrArg (Option.map Reply.priceChange) (decidePriceChange x)⟩
  | .publisherReturns =>
     ⟨"CA:24676.5@RTC24676.5.2000862187",.publisherReturns,_,_,Question.priceChange,Reply.priceChange,
       branchesPriceChange,fun x => congrArg (Option.map Reply.priceChange) (decidePriceChange x)⟩
  | .patentDamages =>
     ⟨"CA:24675@RTC24675.2000862185",.patentDamages,_,_,Question.reconstruct,Reply.reconstruct,
       branchesReconstruct 24675,fun x => congrArg (Option.map Reply.reconstruct) (decideReconstruct 24675 x)⟩
  | .priorDamages =>
     ⟨"CA:24677@RTC24677.2000862188",.priorDamages,_,_,Question.reconstruct,Reply.reconstruct,
       branchesReconstruct 24677,fun x => congrArg (Option.map Reply.reconstruct) (decideReconstruct 24677 x)⟩
  | .claytonDamages =>
     ⟨"CA:24678@RTC24678.2000862189",.claytonDamages,_,_,Question.reconstruct,Reply.reconstruct,
       branchesReconstruct 24678,fun x => congrArg (Option.map Reply.reconstruct) (decideReconstruct 24678 x)⟩
  | .monthPart =>
     ⟨"CA:24679@RTC24679.1961846",.monthPart,_,_,Question.month,Reply.month,
       branchesMonth,fun x => congrArg (Option.map Reply.month) (decideMonth x)⟩
  | .ricQualification =>
     ⟨"US:851",.ricQualification,_,_,Question.diversify,Reply.diversify,
       branchesDiversify false,fun x => congrArg (Option.map Reply.diversify) (decideDiversify false x)⟩
  | .stateFundTax =>
     ⟨"CA:24871@RTC24871.201535938",.stateFundTax,_,_,Question.diversify,Reply.diversify,
       branchesDiversify true,fun x => congrArg (Option.map Reply.diversify) (decideDiversify true x)⟩
  | .ricDeadline =>
     ⟨"US:855",.ricDeadline,_,_,Question.postYear,Reply.postYear,
       branchesPostYear false,fun x => congrArg (Option.map Reply.postYear) (decidePostYear false x)⟩
  | .reitDeadline =>
     ⟨"US:858",.reitDeadline,_,_,Question.postYear,Reply.postYear,
       branchesPostYear true,fun x => congrArg (Option.map Reply.postYear) (decidePostYear true x)⟩
  | .subchapterM =>
     ⟨"CA:24870@RTC24870.201535937",.subchapterM,_,_,Question.postYear,Reply.postYear,
       branchesPostYear false,fun x => congrArg (Option.map Reply.postYear) (decidePostYear false x)⟩
  | .foreignPass =>
     ⟨"US:853",.foreignPass,_,_,Question.passOn,Reply.passOn,
       branchesPassOn true,fun x => congrArg (Option.map Reply.passOn) (decidePassOn true x)⟩
  | .eligibleBonds =>
     ⟨"US:853A",.eligibleBonds,_,_,Question.passOn,Reply.passOn,
       branchesPassOn false,fun x => congrArg (Option.map Reply.passOn) (decidePassOn false x)⟩
  | .fundPayments =>
     ⟨"US:854",.fundPayments,_,_,Question.reported,Reply.reported,
       branchesReported,fun x => congrArg (Option.map Reply.reported) (decideReported x)⟩
  | .trustDates =>
     ⟨"US:859",.trustDates,_,_,Question.calendar,Reply.calendar,
       branchesCalendar,fun x => congrArg (Option.map Reply.calendar) (decideCalendar x)⟩
  | .federalTrust =>
     ⟨"CA:24872.6@RTC24872.6.20171764",.federalTrust,_,_,Question.electionStatus,Reply.electionStatus,
       branchesElectionStatus,fun x => congrArg (Option.map Reply.electionStatus) (decideElectionStatus x)⟩
  | .foreclosed =>
     ⟨"CA:24872.4@RTC24872.4.200318538",.foreclosed,_,_,Question.foreclosure,Reply.foreclosure,
       branchesForeclosure,fun x => congrArg (Option.map Reply.foreclosure) (decideForeclosure x)⟩
  | .trustStatus =>
     ⟨"US:856",.trustStatus,_,_,Question.services,Reply.services,
       branchesServices,fun x => congrArg (Option.map Reply.services) (decideServices x)⟩
  | .ascertainOwnership =>
     ⟨"CA:24872.7@RTC24872.7.2000862198",.ascertainOwnership,_,_,Question.statePenalty,Reply.statePenalty,
       branchesStatePenalty,fun x => congrArg (Option.map Reply.statePenalty) (decideStatePenalty x)⟩
  | .trustIncome =>
     ⟨"US:857",.trustIncome,_,_,Question.trustCharge,Reply.trustCharge,
       branchesTrustCharge false,fun x => congrArg (Option.map Reply.trustCharge) (decideTrustCharge false x)⟩
  | .stateRealtyTax =>
     ⟨"CA:24872@RTC24872.200569173",.stateRealtyTax,_,_,Question.trustCharge,Reply.trustCharge,
       branchesTrustCharge true,fun x => congrArg (Option.map Reply.trustCharge) (decideTrustCharge true x)⟩
  | .minimumRemic =>
     ⟨"CA:24874@RTC24874.199269826",.minimumRemic,_,_,Question.minimumTax,Reply.minimumTax,
       branchesMinimumTax false,fun x => congrArg (Option.map Reply.minimumTax) (decideMinimumTax false x)⟩
  | .minimumLegacy =>
     ⟨"CA:24875@RTC24875.2011296286",.minimumLegacy,_,_,Question.minimumTax,Reply.minimumTax,
       branchesMinimumTax true,fun x => congrArg (Option.map Reply.minimumTax) (decideMinimumTax true x)⟩
  | .startupContribution =>
     ⟨"US:860G",.startupContribution,_,_,Question.lateCash,Reply.lateCash,
       branchesLateCash,fun x => congrArg (Option.map Reply.lateCash) (decideLateCash x)⟩
  | .olderReference =>
     ⟨"CA:24876@RTC24876.2025231116",.olderReference,_,_,Question.retainOld,Reply.retainOld,
       branchesRetainOld,fun x => congrArg (Option.map Reply.retainOld) (decideRetainOld x)⟩
  | .excessBearing =>
     ⟨"US:860E",.excessBearing,_,_,Question.excess,Reply.excess,
       branchesExcess,fun x => congrArg (Option.map Reply.excess) (decideExcess x)⟩
  | .regularDebt =>
     ⟨"US:860B",.regularDebt,_,_,Question.regularNote,Reply.regularNote,
       branchesRegularNote,fun x => congrArg (Option.map Reply.regularNote) (decideRegularNote x)⟩
  | .prohibitedSales =>
     ⟨"US:860F",.prohibitedSales,_,_,Question.poolSales,Reply.poolSales,
       branchesPoolSales,fun x => congrArg (Option.map Reply.poolSales) (decidePoolSales x)⟩
  | .charitableUS =>
     ⟨"US:501",.charitableUS,_,_,Question.hospital,Reply.hospital,
       branchesHospital false,fun x => congrArg (Option.map Reply.hospital) (decideHospital false x)⟩
  | .laundry =>
     ⟨"CA:23704@RTC23704.200025224",.laundry,_,_,Question.hospital,Reply.hospital,
       branchesHospital true,fun x => congrArg (Option.map Reply.hospital) (decideHospital true x)⟩
  | .chargeUS =>
     ⟨"US:511",.chargeUS,_,_,Question.impose,Reply.impose,
       branchesImpose,fun x => congrArg (Option.map Reply.impose) (decideImpose x)⟩
  | .creditUS =>
     ⟨"US:515",.creditUS,_,_,Question.offset,Reply.offset,
       branchesOffset,fun x => congrArg (Option.map Reply.offset) (decideOffset x)⟩
  | .debtCA =>
     ⟨"CA:23735@RTC23735.200086297",.debtCA,_,_,Question.acquired,Reply.acquired,
       branchesAcquired,fun x => congrArg (Option.map Reply.acquired) (decideAcquired x)⟩
  | .agReports =>
     ⟨"CA:23703@RTC23703.20127102",.agReports,_,_,Question.agNotice,Reply.agNotice,
       branchesAgNotice,fun x => congrArg (Option.map Reply.agNotice) (decideAgNotice x)⟩
  | .benefitNotice =>
     ⟨"US:505",.benefitNotice,_,_,Question.benefits,Reply.benefits,
       branchesBenefits false,fun x => congrArg (Option.map Reply.benefits) (decideBenefits false x)⟩
  | .bargained =>
     ⟨"CA:23705@RTC23705.200569156",.bargained,_,_,Question.benefits,Reply.benefits,
       branchesBenefits true,fun x => congrArg (Option.map Reply.benefits) (decideBenefits true x)⟩
  | .instrumentUS =>
     ⟨"US:508",.instrumentUS,_,_,Question.charter,Reply.charter,
       branchesCharter false,fun x => congrArg (Option.map Reply.charter) (decideCharter false x)⟩
  | .instrumentCA =>
     ⟨"CA:23708@RTC23708.198348895",.instrumentCA,_,_,Question.charter,Reply.charter,
       branchesCharter true,fun x => congrArg (Option.map Reply.charter) (decideCharter true x)⟩
  | .publicUS =>
     ⟨"US:509",.publicUS,_,_,Question.continuation,Reply.continuation,
       branchesContinuation,fun x => congrArg (Option.map Reply.continuation) (decideContinuation x)⟩
  | .publicCA =>
     ⟨"CA:23709@RTC23709.198348896",.publicCA,_,_,Question.continuation,Reply.continuation,
       branchesContinuation,fun x => congrArg (Option.map Reply.continuation) (decideContinuation x)⟩
  | .stateBar =>
     ⟨"CA:23703.5@RTC23703.5.200569155",.stateBar,_,_,Question.designated,Reply.designated,
       branchesDesignated,fun x => congrArg (Option.map Reply.designated) (decideDesignated x)⟩
  | .collegeUS =>
     ⟨"US:530",.collegeUS,_,_,Question.deposit,Reply.deposit,
       branchesDeposit,fun x => congrArg (Option.map Reply.deposit) (decideDeposit x)⟩
  | .collegeState =>
     ⟨"CA:23712@RTC23712.20101461",.collegeState,_,_,Question.deposit,Reply.deposit,
       branchesDeposit,fun x => congrArg (Option.map Reply.deposit) (decideDeposit x)⟩
  | .annualState =>
     ⟨"CA:23772@RTC23772.2020594",.annualState,_,_,Question.annual,Reply.annual,
       branchesAnnual,fun x => congrArg (Option.map Reply.annual) (decideAnnual x)⟩
  | .siloUS =>
     ⟨"US:512",.siloUS,_,_,Question.silos,Reply.silos,
       branchesSilos false,fun x => congrArg (Option.map Reply.silos) (decideSilos false x)⟩
  | .siloCA =>
     ⟨"CA:23732@RTC23732.2015303490",.siloCA,_,_,Question.silos,Reply.silos,
       branchesSilos true,fun x => congrArg (Option.map Reply.silos) (decideSilos true x)⟩
  | .regularBooks =>
     ⟨"US:446",.regularBooks,_,_,Question.books,Reply.books,
       branchesBooks,fun x => congrArg (Option.map Reply.books) (decideBooks x)⟩
  | .regularBooksCA =>
     ⟨"CA:24651@RTC24651.19871139159",.regularBooksCA,_,_,Question.books,Reply.books,
       branchesBooks,fun x => congrArg (Option.map Reply.books) (decideBooks x)⟩
  | .periodChange =>
     ⟨"CA:24633.5@RTC24633.5.2000862177",.periodChange,_,_,Question.shortAllocation,Reply.shortAllocation,
       branchesShortAllocation,fun x => congrArg (Option.map Reply.shortAllocation) (decideShortAllocation x)⟩
  | .nuclearFund =>
     ⟨"US:468A",.nuclearFund,_,_,Question.plantTax,Reply.plantTax,
       branchesPlantTax false,fun x => congrArg (Option.map Reply.plantTax) (decidePlantTax false x)⟩
  | .plantContributions =>
     ⟨"CA:24690@RTC24690.2000862191",.plantContributions,_,_,Question.plantTax,Reply.plantTax,
       branchesPlantTax true,fun x => congrArg (Option.map Reply.plantTax) (decidePlantTax true x)⟩
  | .settlementFund =>
     ⟨"US:468B",.settlementFund,_,_,Question.courtTax,Reply.courtTax,
       branchesCourtTax false,fun x => congrArg (Option.map Reply.courtTax) (decideCourtTax false x)⟩
  | .civilFund =>
     ⟨"CA:24693@RTC24693.199387773",.civilFund,_,_,Question.courtTax,Reply.courtTax,
       branchesCourtTax true,fun x => congrArg (Option.map Reply.courtTax) (decideCourtTax true x)⟩

variable (sources : EntityFocus → Paragraphs.Page)
def sourceKeys := LocalCases.keys sources checkedItems
def localCertificates (src : allBound sectionPlan sources) :=
     checkedItems.map (LocalCases.certify sectionPlan sources src)
theorem local_sections_complete (src : allBound sectionPlan sources) :
     Whole.complete (sourceKeys sources) (localCertificates sources src) 2025 :=
    LocalCases.table_complete _ _ _ src (by intro h; cases h)
end TaxLaw.EntityIncomeLaw

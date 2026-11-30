import TaxLaw.BusinessCreditsSpecialNoticesRules
namespace TaxLaw.BusinessCreditsSpecialNoticesLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def specialNoticesCode : SpecialNoticesQuestion → Code
  | .benefitUnemployment .. => .benefitUnemployment
  | .energyProgramReturn .. => .energyProgramReturn
  | .incomeTaxRefund .. => .incomeTaxRefund
  | .socialPayStatement .. => .socialPayStatement
  | .additionalRailAmounts .. => .additionalRailAmounts
  | .careBenefitsLetter .. => .careBenefitsLetter
  | .purchasesForResale .. => .purchasesForResale
  | .chargedCareCombination .. => .chargedCareCombination
  | .collateralTaken .. => .collateralTaken
  | .exchangeNotice .. => .exchangeNotice
  | .federalContractNotice .. => .federalContractNotice
  | .studentPayments .. => .studentPayments
  | .acquisitionPool .. => .acquisitionPool

theorem specialNotices_every_paragraph (x : SpecialNoticesQuestion) :
    coveredRows (specialNoticesPlan x) (specialNoticesCode x).words ∧
    consequence ⟨specialNoticesCode x,some true,.specialNotices x⟩ = .effect (.specialNotices (decidePlan (specialNoticesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def eventNotificationsCode : EventNotificationsQuestion → Code
  | .commercialCash .. => .commercialCash
  | .donationDisposition .. => .donationDisposition
  | .governmentSettlement .. => .governmentSettlement
  | .policyStatements .. => .policyStatements
  | .earlyCareCopy .. => .earlyCareCopy

theorem eventNotifications_every_paragraph (x : EventNotificationsQuestion) :
    coveredRows (eventNotificationsPlan x) (eventNotificationsCode x).words ∧
    consequence ⟨eventNotificationsCode x,some true,.eventNotifications x⟩ = .effect (.eventNotifications (decidePlan (eventNotificationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employerFilingsCode : EmployerFilingsQuestion → Code
  | .transferStatement .. => .transferStatement
  | .pensionReports .. => .pensionReports
  | .healthSupplyNotice .. => .healthSupplyNotice
  | .largeHealthNotice .. => .largeHealthNotice
  | .separatedVesting .. => .separatedVesting
  | .pensionMergerTime .. => .pensionMergerTime
  | .planValuation .. => .planValuation
  | .fringeReport .. => .fringeReport
  | .insuredWorkforce .. => .insuredWorkforce
  | .marketRepayment .. => .marketRepayment

theorem employerFilings_every_paragraph (x : EmployerFilingsQuestion) :
    coveredRows (employerFilingsPlan x) (employerFilingsCode x).words ∧
    consequence ⟨employerFilingsCode x,some true,.employerFilings x⟩ = .effect (.employerFilings (decidePlan (employerFilingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignDocumentsCode : ForeignDocumentsQuestion → Code
  | .foreignControlReport .. => .foreignControlReport
  | .officerHolding .. => .officerHolding
  | .foreignOwnedReport .. => .foreignOwnedReport
  | .outboundNotice .. => .outboundNotice
  | .foreignUSReport .. => .foreignUSReport
  | .foreignAccountAssets .. => .foreignAccountAssets
  | .interestDisclosure .. => .interestDisclosure

theorem foreignDocuments_every_paragraph (x : ForeignDocumentsQuestion) :
    coveredRows (foreignDocumentsPlan x) (foreignDocumentsCode x).words ∧
    consequence ⟨foreignDocumentsCode x,some true,.foreignDocuments x⟩ = .effect (.foreignDocuments (decidePlan (foreignDocumentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def familyDisclosuresCode : FamilyDisclosuresQuestion → Code
  | .affectedTrust .. => .affectedTrust
  | .directPropertyInvestment .. => .directPropertyInvestment
  | .passportNoticeDue .. => .passportNoticeDue
  | .largeOverseasGift .. => .largeOverseasGift
  | .exitingPerson .. => .exitingPerson
  | .settlementCorporation .. => .settlementCorporation

theorem familyDisclosures_every_paragraph (x : FamilyDisclosuresQuestion) :
    coveredRows (familyDisclosuresPlan x) (familyDisclosuresCode x).words ∧
    consequence ⟨familyDisclosuresCode x,some true,.familyDisclosures x⟩ = .effect (.familyDisclosures (decidePlan (familyDisclosuresPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def basisAndClosingCode : BasisAndClosingQuestion → Code
  | .estateBasisCopy .. => .estateBasisCopy
  | .fiduciaryReferences .. => .fiduciaryReferences
  | .closingCorporation .. => .closingCorporation
  | .brokerAmounts .. => .brokerAmounts
  | .coveredTransfer .. => .coveredTransfer
  | .organizationBasis .. => .organizationBasis
  | .taxableAcquisition .. => .taxableAcquisition

theorem basisAndClosing_every_paragraph (x : BasisAndClosingQuestion) :
    coveredRows (basisAndClosingPlan x) (basisAndClosingCode x).words ∧
    consequence ⟨basisAndClosingCode x,some true,.basisAndClosing x⟩ = .effect (.basisAndClosing (decidePlan (basisAndClosingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def addressesAndNoticesCode : AddressesAndNoticesQuestion → Code
  | .filingDestination .. => .filingDestination
  | .conventionSecrecy .. => .conventionSecrecy
  | .statisticsRelease .. => .statisticsRelease
  | .identifierNotice .. => .identifierNotice
  | .appealNotice .. => .appealNotice
  | .overridingTreaty .. => .overridingTreaty
  | .purchasedContribution .. => .purchasedContribution
  | .prisonListDue .. => .prisonListDue

theorem addressesAndNotices_every_paragraph (x : AddressesAndNoticesQuestion) :
    coveredRows (addressesAndNoticesPlan x) (addressesAndNoticesCode x).words ∧
    consequence ⟨addressesAndNoticesCode x,some true,.addressesAndNotices x⟩ = .effect (.addressesAndNotices (decidePlan (addressesAndNoticesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def accessToPublicFilesCode : AccessToPublicFilesQuestion → Code
  | .inspectingExempt .. => .inspectingExempt
  | .determinationDates .. => .determinationDates

theorem accessToPublicFiles_every_paragraph (x : AccessToPublicFilesQuestion) :
    coveredRows (accessToPublicFilesPlan x) (accessToPublicFilesCode x).words ∧
    consequence ⟨accessToPublicFilesCode x,some true,.accessToPublicFiles x⟩ = .effect (.accessToPublicFiles (decidePlan (accessToPublicFilesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def disclosurePolicyCode : ReturnDisclosureInquiry → Code
  | .confidentialityReview .. => .confidentialityReview

theorem disclosurePolicy_every_paragraph (x : ReturnDisclosureInquiry) :
    coveredRows (disclosurePolicyPlan x) (disclosurePolicyCode x).words ∧
    consequence ⟨disclosurePolicyCode x,some true,.disclosurePolicy x⟩ = .effect (.disclosurePolicy (decidePlan (disclosurePolicyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def paymentExtensionsCode : PaymentExtensionsQuestion → Code
  | .payOnDemand .. => .payOnDemand
  | .employerQuarter .. => .employerQuarter
  | .agreementPrice .. => .agreementPrice
  | .postponeTax .. => .postponeTax
  | .delayedRemainder .. => .delayedRemainder
  | .anticipatedLoss .. => .anticipatedLoss
  | .recoveredInstallments .. => .recoveredInstallments

theorem paymentExtensions_every_paragraph (x : PaymentExtensionsQuestion) :
    coveredRows (paymentExtensionsPlan x) (paymentExtensionsCode x).words ∧
    consequence ⟨paymentExtensionsCode x,some true,.paymentExtensions x⟩ = .effect (.paymentExtensions (decidePlan (paymentExtensionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def familyEstatePaymentCode : FamilyEstatePaymentQuestion → Code
  | .estateFirmPayment .. => .estateFirmPayment

theorem familyEstatePayment_every_paragraph (x : FamilyEstatePaymentQuestion) :
    coveredRows (familyEstatePaymentPlan x) (familyEstatePaymentCode x).words ∧
    consequence ⟨familyEstatePaymentCode x,some true,.familyEstatePayment x⟩ = .effect (.familyEstatePayment (decidePlan (familyEstatePaymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def initialCollectionCode : InitialCollectionQuestion → Code
  | .exciseDueDay .. => .exciseDueDay
  | .disasterDemand .. => .disasterDemand
  | .contactBar .. => .contactBar
  | .certifiedSupport .. => .certifiedSupport
  | .contractRecovery .. => .contractRecovery
  | .complianceOutlay .. => .complianceOutlay
  | .commercialPayment .. => .commercialPayment
  | .paymentReceipts .. => .paymentReceipts

theorem initialCollection_every_paragraph (x : InitialCollectionQuestion) :
    coveredRows (initialCollectionPlan x) (initialCollectionCode x).words ∧
    consequence ⟨initialCollectionCode x,some true,.initialCollection x⟩ = .effect (.initialCollection (decidePlan (initialCollectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def noticeAndCourtCode : NoticeAndCourtQuestion → Code
  | .initialNotice .. => .initialNotice
  | .supplementMaterial .. => .supplementMaterial
  | .assessmentAuthorities .. => .assessmentAuthorities
  | .mailDeficiency .. => .mailDeficiency
  | .petitionLimits .. => .petitionLimits
  | .redetermineMore .. => .redetermineMore
  | .finalCourtAmount .. => .finalCourtAmount
  | .proceduralCrossReferences .. => .proceduralCrossReferences

theorem noticeAndCourt_every_paragraph (x : NoticeAndCourtQuestion) :
    coveredRows (noticeAndCourtPlan x) (noticeAndCourtCode x).words ∧
    consequence ⟨noticeAndCourtCode x,some true,.noticeAndCourt x⟩ = .effect (.noticeAndCourt (decidePlan (noticeAndCourtPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeAndLeviesCode : IncomeAndLeviesQuestion → Code
  | .lienReview .. => .lienReview
  | .hearingLevy .. => .hearingLevy
  | .levyMaximum .. => .levyMaximum
  | .exemptionLevy .. => .exemptionLevy

theorem incomeAndLevies_every_paragraph (x : IncomeAndLeviesQuestion) :
    coveredRows (incomeAndLeviesPlan x) (incomeAndLeviesCode x).words ∧
    consequence ⟨incomeAndLeviesCode x,some true,.incomeAndLevies x⟩ = .effect (.incomeAndLevies (decidePlan (incomeAndLeviesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def lienPrioritiesCode : LienPrioritiesQuestion → Code
  | .securityPriority .. => .securityPriority
  | .tenYearPledge .. => .tenYearPledge
  | .dischargeOptions .. => .dischargeOptions
  | .wrongfulLienError .. => .wrongfulLienError
  | .otherLienStatutes .. => .otherLienStatutes
  | .enterpriseSecurity .. => .enterpriseSecurity
  | .specialUsePledge .. => .specialUsePledge

theorem lienPriorities_every_paragraph (x : LienPrioritiesQuestion) :
    coveredRows (lienPrioritiesPlan x) (lienPrioritiesCode x).words ∧
    consequence ⟨lienPrioritiesCode x,some true,.lienPriorities x⟩ = .effect (.lienPriorities (decidePlan (lienPrioritiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def seizureAndReleaseCode : SeizureAndReleaseQuestion → Code
  | .refusalAmounts .. => .refusalAmounts
  | .auctionTiming .. => .auctionTiming
  | .perishableAuction .. => .perishableAuction
  | .redemptionDeadline .. => .redemptionDeadline
  | .deedAfterLevy .. => .deedAfterLevy
  | .seizedTitle .. => .seizedTitle
  | .foreclosureRecord .. => .foreclosureRecord
  | .collectionDistribution .. => .collectionDistribution
  | .wrongfulReversal .. => .wrongfulReversal
  | .levyCitations .. => .levyCitations

theorem seizureAndRelease_every_paragraph (x : SeizureAndReleaseQuestion) :
    coveredRows (seizureAndReleasePlan x) (seizureAndReleaseCode x).words ∧
    consequence ⟨seizureAndReleaseCode x,some true,.seizureAndRelease x⟩ = .effect (.seizureAndRelease (decidePlan (seizureAndReleasePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def consumerRefundsCode : ConsumerRefundsQuestion → Code
  | .stockDecline .. => .stockDecline
  | .serviceOverpaid .. => .serviceOverpaid
  | .salesArticleClaims .. => .salesArticleClaims
  | .taxOnWagerReturn .. => .taxOnWagerReturn
  | .refundAuthorities .. => .refundAuthorities
  | .commodityBurden .. => .commodityBurden

theorem consumerRefunds_every_paragraph (x : ConsumerRefundsQuestion) :
    coveredRows (consumerRefundsPlan x) (consumerRefundsCode x).words ∧
    consequence ⟨consumerRefundsCode x,some true,.consumerRefunds x⟩ = .effect (.consumerRefunds (decidePlan (consumerRefundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundRoutingCode : RefundRoutingQuestion → Code
  | .refundAllocation .. => .refundAllocation
  | .abatementPeriods .. => .abatementPeriods
  | .committeeRefund .. => .committeeRefund
  | .tentativeAmounts .. => .tentativeAmounts

theorem refundRouting_every_paragraph (x : RefundRoutingQuestion) :
    coveredRows (refundRoutingPlan x) (refundRoutingCode x).words ∧
    consequence ⟨refundRoutingCode x,some true,.refundRouting x⟩ = .effect (.refundRouting (decidePlan (refundRoutingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recoveryFamilyCode : RecoveryFamilyQuestion → Code
  | .firstStimulus .. => .firstStimulus
  | .secondStimulus .. => .secondStimulus
  | .thirdStimulus .. => .thirdStimulus

theorem recoveryFamily_every_paragraph (x : RecoveryFamilyQuestion) :
    coveredRows (recoveryFamilyPlan x) (recoveryFamilyCode x).words ∧
    consequence ⟨recoveryFamilyCode x,some true,.recoveryFamily x⟩ = .effect (.recoveryFamily (decidePlan (recoveryFamilyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def periodAwardsCode : PeriodAwardsQuestion → Code
  | .continuationPremium .. => .continuationPremium
  | .depositedMatch .. => .depositedMatch

theorem periodAwards_every_paragraph (x : PeriodAwardsQuestion) :
    coveredRows (periodAwardsPlan x) (periodAwardsCode x).words ∧
    consequence ⟨periodAwardsCode x,some true,.periodAwards x⟩ = .effect (.periodAwards (decidePlan (periodAwardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .benefitUnemployment => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.benefitUnemployment (letterFacts .unemployment 10))
  | .energyProgramReturn => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.energyProgramReturn (letterFacts .energy 716))
  | .incomeTaxRefund => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.incomeTaxRefund (letterFacts .stateTaxRefund 70))
  | .socialPayStatement => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.socialPayStatement (letterFacts .social 18000))
  | .additionalRailAmounts => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.additionalRailAmounts (letterFacts .railAdditional 3010))
  | .careBenefitsLetter => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.careBenefitsLetter (letterFacts .carePolicy 13000))
  | .purchasesForResale => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.purchasesForResale (letterFacts .fishCashResale 600))
  | .chargedCareCombination => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.chargedCareCombination (letterFacts .eligibleCharge 900))
  | .collateralTaken => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.collateralTaken ⟨⟨true,true,false,true,true⟩,500,370,390,false,false,{}⟩)
  | .exchangeNotice => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.exchangeNotice ⟨true,false,false,{}⟩)
  | .federalContractNotice => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.federalContractNotice ⟨⟨true,false,50000,25000⟩,.executive,false,false,false,false,{}⟩)
  | .studentPayments => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.studentPayments ⟨.institution,true,true,false,18000,5000,500,{}⟩)
  | .acquisitionPool => interpretationOf library specialNoticesCode specialNoticesPlan
      .specialNotices .specialNotices specialNotices_every_paragraph (.acquisitionPool ⟨⟨2025,7,1⟩,.public170,true,true,false,false,false,false,false,{}⟩)
  | .commercialCash => interpretationOf library eventNotificationsCode eventNotificationsPlan
      .eventNotifications .eventNotifications eventNotifications_every_paragraph (.commercialCash (machineReceipt 10001))
  | .donationDisposition => interpretationOf library eventNotificationsCode eventNotificationsPlan
      .eventNotifications .eventNotifications eventNotifications_every_paragraph (.donationDisposition ⟨⟨2024,7,1⟩,⟨2025,2,20⟩,⟨2025,1,1⟩,⟨2025,12,31⟩,true,false,false,true,true,false,5400,3700,0,[]⟩)
  | .governmentSettlement => interpretationOf library eventNotificationsCode eventNotificationsPlan
      .eventNotifications .eventNotifications eventNotifications_every_paragraph (.governmentSettlement ⟨⟨2025,11,3⟩,true,true,true,false,65000,20000,40000,none⟩)
  | .policyStatements => interpretationOf library eventNotificationsCode eventNotificationsPlan
      .eventNotifications .eventNotifications eventNotifications_every_paragraph (.policyStatements ⟨.acquirer,⟨2025,12,30⟩,none,true,false,false,false,false,false,10000,520,9450,[⟨2026,2,16⟩]⟩)
  | .earlyCareCopy => interpretationOf library eventNotificationsCode eventNotificationsPlan
      .eventNotifications .eventNotifications eventNotifications_every_paragraph (.earlyCareCopy (⟨⟨2025,12,30⟩,true,1200,50,some ⟨2025,12,30⟩,[]⟩))
  | .transferStatement => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.transferStatement ⟨⟨2025,true,false,false,false⟩,true,true,[]⟩)
  | .pensionReports => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.pensionReports vestingWorkers)
  | .healthSupplyNotice => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.healthSupplyNotice requestedHealth)
  | .largeHealthNotice => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.largeHealthNotice requestedHealth)
  | .separatedVesting => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.separatedVesting vestingWorkers)
  | .pensionMergerTime => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.pensionMergerTime vestingWorkers)
  | .planValuation => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.planValuation vestingWorkers)
  | .fringeReport => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.fringeReport ⟨127,95,70,12,2,35000,false,false⟩)
  | .insuredWorkforce => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.insuredWorkforce ⟨12,150,12,2,1800000,true⟩)
  | .marketRepayment => interpretationOf library employerFilingsCode employerFilingsPlan
      .employerFilings .employerFilings employerFilings_every_paragraph (.marketRepayment 350)
  | .foreignControlReport => interpretationOf library foreignDocumentsCode foreignDocumentsPlan
      .foreignDocuments .foreignDocuments foreignDocuments_every_paragraph (.foreignControlReport nonfilerCFC)
  | .officerHolding => interpretationOf library foreignDocumentsCode foreignDocumentsPlan
      .foreignDocuments .foreignDocuments foreignDocuments_every_paragraph (.officerHolding tenPercentInterest)
  | .foreignOwnedReport => interpretationOf library foreignDocumentsCode foreignDocumentsPlan
      .foreignDocuments .foreignDocuments foreignDocuments_every_paragraph (.foreignOwnedReport (nonfiler5472 true))
  | .outboundNotice => interpretationOf library foreignDocumentsCode foreignDocumentsPlan
      .foreignDocuments .foreignDocuments foreignDocuments_every_paragraph (.outboundNotice proposedOutbound)
  | .foreignUSReport => interpretationOf library foreignDocumentsCode foreignDocumentsPlan
      .foreignDocuments .foreignDocuments foreignDocuments_every_paragraph (.foreignUSReport (nonfiler5472 false))
  | .foreignAccountAssets => interpretationOf library foreignDocumentsCode foreignDocumentsPlan
      .foreignDocuments .foreignDocuments foreignDocuments_every_paragraph (.foreignAccountAssets (⟨TaxLaw.Preparers.interests 150001 91 false,[.account],false,false,false,false⟩))
  | .interestDisclosure => interpretationOf library foreignDocumentsCode foreignDocumentsPlan
      .foreignDocuments .foreignDocuments foreignDocuments_every_paragraph (.interestDisclosure tenPercentInterest)
  | .affectedTrust => interpretationOf library familyDisclosuresCode familyDisclosuresPlan
      .familyDisclosures .familyDisclosures familyDisclosures_every_paragraph (.affectedTrust distributedAbroad)
  | .directPropertyInvestment => interpretationOf library familyDisclosuresCode familyDisclosuresPlan
      .familyDisclosures .familyDisclosures familyDisclosures_every_paragraph (.directPropertyInvestment ⟨20000,22000,8000,true,false,false,true,true⟩)
  | .passportNoticeDue => interpretationOf library familyDisclosuresCode familyDisclosuresPlan
      .familyDisclosures .familyDisclosures familyDisclosures_every_paragraph (.passportNoticeDue ⟨true,false,false,false,1⟩)
  | .largeOverseasGift => interpretationOf library familyDisclosuresCode familyDisclosuresPlan
      .familyDisclosures .familyDisclosures familyDisclosures_every_paragraph (.largeOverseasGift (TaxLaw.ReturnsData.donations false [67000,33500] 2))
  | .exitingPerson => interpretationOf library familyDisclosuresCode familyDisclosuresPlan
      .familyDisclosures .familyDisclosures familyDisclosures_every_paragraph (.exitingPerson residentLoss)
  | .settlementCorporation => interpretationOf library familyDisclosuresCode familyDisclosuresPlan
      .familyDisclosures .familyDisclosures familyDisclosures_every_paragraph (.settlementCorporation ⟨⟨2025,6,1⟩,⟨2026,4,15⟩,300,900,600,110,true,true,[]⟩)
  | .estateBasisCopy => interpretationOf library basisAndClosingCode basisAndClosingPlan
      .basisAndClosing .basisAndClosing basisAndClosing_every_paragraph (.estateBasisCopy (⟨⟨true,19800000,0,0⟩,⟨2025,6,16⟩,false,false,false,320000,some ⟨2025,5,1⟩,some ⟨2025,2,1⟩,none,[]⟩))
  | .fiduciaryReferences => interpretationOf library basisAndClosingCode basisAndClosingPlan
      .basisAndClosing .basisAndClosing basisAndClosing_every_paragraph (.fiduciaryReferences 0)
  | .closingCorporation => interpretationOf library basisAndClosingCode basisAndClosingPlan
      .basisAndClosing .basisAndClosing basisAndClosing_every_paragraph (.closingCorporation issuerResolution)
  | .brokerAmounts => interpretationOf library basisAndClosingCode basisAndClosingPlan
      .basisAndClosing .basisAndClosing basisAndClosing_every_paragraph (.brokerAmounts propertyClosing)
  | .coveredTransfer => interpretationOf library basisAndClosingCode basisAndClosingPlan
      .basisAndClosing .basisAndClosing basisAndClosing_every_paragraph (.coveredTransfer routineBroker)
  | .organizationBasis => interpretationOf library basisAndClosingCode basisAndClosingPlan
      .basisAndClosing .basisAndClosing basisAndClosing_every_paragraph (.organizationBasis routineBroker)
  | .taxableAcquisition => interpretationOf library basisAndClosingCode basisAndClosingPlan
      .basisAndClosing .basisAndClosing basisAndClosing_every_paragraph (.taxableAcquisition issuerResolution)
  | .filingDestination => interpretationOf library addressesAndNoticesCode addressesAndNoticesPlan
      .addressesAndNotices .addressesAndNotices addressesAndNotices_every_paragraph (.filingDestination ⟨.person,false,false,false,false,false,true,true,false,false⟩)
  | .conventionSecrecy => interpretationOf library addressesAndNoticesCode addressesAndNoticesPlan
      .addressesAndNotices .addressesAndNotices addressesAndNotices_every_paragraph (.conventionSecrecy ⟨.agreement,true,false,false,false,true,true,false,true,true⟩)
  | .statisticsRelease => interpretationOf library addressesAndNoticesCode addressesAndNoticesPlan
      .addressesAndNotices .addressesAndNotices addressesAndNotices_every_paragraph (.statisticsRelease ⟨true,false,false,false,false,0⟩)
  | .identifierNotice => interpretationOf library addressesAndNoticesCode addressesAndNoticesPlan
      .addressesAndNotices .addressesAndNotices addressesAndNotices_every_paragraph (.identifierNotice idExpirationExample)
  | .appealNotice => interpretationOf library addressesAndNoticesCode addressesAndNoticesPlan
      .addressesAndNotices .addressesAndNotices addressesAndNotices_every_paragraph (.appealNotice fundraisingLetter)
  | .overridingTreaty => interpretationOf library addressesAndNoticesCode addressesAndNoticesPlan
      .addressesAndNotices .addressesAndNotices addressesAndNotices_every_paragraph (.overridingTreaty ⟨true,false,false⟩)
  | .purchasedContribution => interpretationOf library addressesAndNoticesCode addressesAndNoticesPlan
      .addressesAndNotices .addressesAndNotices addressesAndNotices_every_paragraph (.purchasedContribution ({fundraisingLetter with within170 := true, political := false}))
  | .prisonListDue => interpretationOf library addressesAndNoticesCode addressesAndNoticesPlan
      .addressesAndNotices .addressesAndNotices addressesAndNotices_every_paragraph (.prisonListDue ⟨2025,17,true,false⟩)
  | .inspectingExempt => interpretationOf library accessToPublicFilesCode accessToPublicFilesPlan
      .accessToPublicFiles .accessToPublicFiles accessToPublicFiles_every_paragraph (.inspectingExempt inspectionAtOffice)
  | .determinationDates => interpretationOf library accessToPublicFilesCode accessToPublicFilesPlan
      .accessToPublicFiles .accessToPublicFiles accessToPublicFiles_every_paragraph (.determinationDates corporateRuling)
  | .confidentialityReview => interpretationOf library disclosurePolicyCode disclosurePolicyPlan
      .disclosurePolicy .disclosurePolicy disclosurePolicy_every_paragraph (.confidentialityReview jointPrivacyRequest)
  | .payOnDemand => interpretationOf library paymentExtensionsCode paymentExtensionsPlan
      .paymentExtensions .paymentExtensions paymentExtensions_every_paragraph (.payOnDemand ⟨.ordinary,⟨2025,11,5⟩,true,false,600,55,80,0⟩)
  | .employerQuarter => interpretationOf library paymentExtensionsCode paymentExtensionsPlan
      .paymentExtensions .paymentExtensions paymentExtensions_every_paragraph (.employerQuarter ⟨2,2,81000,1600,0,false,[],none⟩)
  | .agreementPrice => interpretationOf library paymentExtensionsCode paymentExtensionsPlan
      .paymentExtensions .paymentExtensions paymentExtensions_every_paragraph (.agreementPrice levelAgreement)
  | .postponeTax => interpretationOf library paymentExtensionsCode paymentExtensionsPlan
      .paymentExtensions .paymentExtensions paymentExtensions_every_paragraph (.postponeTax ({estateRemainder with source := .estateTax}))
  | .delayedRemainder => interpretationOf library paymentExtensionsCode paymentExtensionsPlan
      .paymentExtensions .paymentExtensions paymentExtensions_every_paragraph (.delayedRemainder estateRemainder)
  | .anticipatedLoss => interpretationOf library paymentExtensionsCode paymentExtensionsPlan
      .paymentExtensions .paymentExtensions paymentExtensions_every_paragraph (.anticipatedLoss ⟨⟨2026,4,15⟩,none,none,2025,20000,6100,0,3000,4200,200,3500,true,false,false,false,false⟩)
  | .recoveredInstallments => interpretationOf library paymentExtensionsCode paymentExtensionsPlan
      .paymentExtensions .paymentExtensions paymentExtensions_every_paragraph (.recoveredInstallments delayRecoveries)
  | .estateFirmPayment => interpretationOf library familyEstatePaymentCode familyEstatePaymentPlan
      .familyEstatePayment .familyEstatePayment familyEstatePayment_every_paragraph (.estateFirmPayment inheritedFirm)
  | .exciseDueDay => interpretationOf library initialCollectionCode initialCollectionPlan
      .initialCollection .initialCollection initialCollection_every_paragraph (.exciseDueDay ⟨.otherExcise,⟨2025,9,17⟩,⟨2025,10,1⟩,8200,true,true,true,true,[],none⟩)
  | .disasterDemand => interpretationOf library initialCollectionCode initialCollectionPlan
      .initialCollection .initialCollection initialCollection_every_paragraph (.disasterDemand (TaxLaw.DueProcess.flood 27 false))
  | .contactBar => interpretationOf library initialCollectionCode initialCollectionPlan
      .initialCollection .initialCollection initialCollection_every_paragraph (.contactBar ⟨482,.none,false,false,false,true,false,false⟩)
  | .certifiedSupport => interpretationOf library initialCollectionCode initialCollectionPlan
      .initialCollection .initialCollection initialCollection_every_paragraph (.certifiedSupport ⟨⟨2025,7,10⟩,500,820,200,true,true,false⟩)
  | .contractRecovery => interpretationOf library initialCollectionCode initialCollectionPlan
      .initialCollection .initialCollection initialCollection_every_paragraph (.contractRecovery referredExample)
  | .complianceOutlay => interpretationOf library initialCollectionCode initialCollectionPlan
      .initialCollection .initialCollection initialCollection_every_paragraph (.complianceOutlay referredExample)
  | .commercialPayment => interpretationOf library initialCollectionCode initialCollectionPlan
      .initialCollection .initialCollection initialCollection_every_paragraph (.commercialPayment acceptedDraft)
  | .paymentReceipts => interpretationOf library initialCollectionCode initialCollectionPlan
      .initialCollection .initialCollection initialCollection_every_paragraph (.paymentReceipts acceptedDraft)
  | .initialNotice => interpretationOf library noticeAndCourtCode noticeAndCourtPlan
      .noticeAndCourt .noticeAndCourt noticeAndCourt_every_paragraph (.initialNotice erroneousWithholding)
  | .supplementMaterial => interpretationOf library noticeAndCourtCode noticeAndCourtPlan
      .noticeAndCourt .noticeAndCourt noticeAndCourt_every_paragraph (.supplementMaterial erroneousWithholding)
  | .assessmentAuthorities => interpretationOf library noticeAndCourtCode noticeAndCourtPlan
      .noticeAndCourt .noticeAndCourt noticeAndCourt_every_paragraph (.assessmentAuthorities 0)
  | .mailDeficiency => interpretationOf library noticeAndCourtCode noticeAndCourtPlan
      .noticeAndCourt .noticeAndCourt noticeAndCourt_every_paragraph (.mailDeficiency incomeCourtFile)
  | .petitionLimits => interpretationOf library noticeAndCourtCode noticeAndCourtPlan
      .noticeAndCourt .noticeAndCourt noticeAndCourt_every_paragraph (.petitionLimits ({incomeCourtFile with clerical := .arithmetic, errorDefinitionAndReturnFace := true, noticeExplainsError := true, abatementRequested := some ⟨2025,2,18⟩}))
  | .redetermineMore => interpretationOf library noticeAndCourtCode noticeAndCourtPlan
      .noticeAndCourt .noticeAndCourt noticeAndCourt_every_paragraph (.redetermineMore incomeCourtFile)
  | .finalCourtAmount => interpretationOf library noticeAndCourtCode noticeAndCourtPlan
      .noticeAndCourt .noticeAndCourt noticeAndCourt_every_paragraph (.finalCourtAmount incomeCourtFile)
  | .proceduralCrossReferences => interpretationOf library noticeAndCourtCode noticeAndCourtPlan
      .noticeAndCourt .noticeAndCourt noticeAndCourt_every_paragraph (.proceduralCrossReferences 0)
  | .lienReview => interpretationOf library incomeAndLeviesCode incomeAndLeviesPlan
      .incomeAndLevies .incomeAndLevies incomeAndLevies_every_paragraph (.lienReview hearingSample)
  | .hearingLevy => interpretationOf library incomeAndLeviesCode incomeAndLeviesPlan
      .incomeAndLevies .incomeAndLevies incomeAndLevies_every_paragraph (.hearingLevy hearingSample)
  | .levyMaximum => interpretationOf library incomeAndLeviesCode incomeAndLeviesPlan
      .incomeAndLevies .incomeAndLevies incomeAndLevies_every_paragraph (.levyMaximum weeklyLevy)
  | .exemptionLevy => interpretationOf library incomeAndLeviesCode incomeAndLeviesPlan
      .incomeAndLevies .incomeAndLevies incomeAndLevies_every_paragraph (.exemptionLevy weeklyLevy)
  | .securityPriority => interpretationOf library lienPrioritiesCode lienPrioritiesPlan
      .lienPriorities .lienPriorities lienPriorities_every_paragraph (.securityPriority casualPurchase)
  | .tenYearPledge => interpretationOf library lienPrioritiesCode lienPrioritiesPlan
      .lienPriorities .lienPriorities lienPriorities_every_paragraph (.tenYearPledge ({familyPledge with installment := none, recipientLiable := true, due := true}))
  | .dischargeOptions => interpretationOf library lienPrioritiesCode lienPrioritiesPlan
      .lienPriorities .lienPriorities lienPriorities_every_paragraph (.dischargeOptions substituteRequest)
  | .wrongfulLienError => interpretationOf library lienPrioritiesCode lienPrioritiesPlan
      .lienPriorities .lienPriorities lienPriorities_every_paragraph (.wrongfulLienError ({substituteRequest with errorAppeal := true, erroneousOn := some ⟨2025,1,8⟩}))
  | .otherLienStatutes => interpretationOf library lienPrioritiesCode lienPrioritiesPlan
      .lienPriorities .lienPriorities lienPriorities_every_paragraph (.otherLienStatutes 0)
  | .enterpriseSecurity => interpretationOf library lienPrioritiesCode lienPrioritiesPlan
      .lienPriorities .lienPriorities lienPriorities_every_paragraph (.enterpriseSecurity familyPledge)
  | .specialUsePledge => interpretationOf library lienPrioritiesCode lienPrioritiesPlan
      .lienPriorities .lienPriorities lienPriorities_every_paragraph (.specialUsePledge ({familyPledge with specialUseElection := some ⟨2025,10,1⟩, adjustedTaxDifference := 500000}))
  | .refusalAmounts => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.refusalAmounts ⟨.bank,⟨2025,11,8⟩,4000,1500,0,0,8900,600,50,20,true,false,false⟩)
  | .auctionTiming => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.auctionTiming sampleForeclosure)
  | .perishableAuction => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.perishableAuction ⟨3000,2800,true,true,true,true⟩)
  | .redemptionDeadline => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.redemptionDeadline sampleForeclosure)
  | .deedAfterLevy => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.deedAfterLevy ({sampleForeclosure with daysLater := 181, certificateSurrendered := true}))
  | .seizedTitle => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.seizedTitle ({sampleForeclosure with asset := .shares, claimJunior := true}))
  | .foreclosureRecord => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.foreclosureRecord sampleForeclosure)
  | .collectionDistribution => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.collectionDistribution sampleForeclosure.cash)
  | .wrongfulReversal => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.wrongfulReversal returnedProceeds)
  | .levyCitations => interpretationOf library seizureAndReleaseCode seizureAndReleasePlan
      .seizureAndRelease .seizureAndRelease seizureAndRelease_every_paragraph (.levyCitations 0)
  | .stockDecline => interpretationOf library consumerRefundsCode consumerRefundsPlan
      .consumerRefunds .consumerRefunds consumerRefunds_every_paragraph (.stockDecline ⟨true,true,true,false,true,⟨2028,12,24⟩,⟨2029,1,5⟩,⟨2029,2,20⟩,9000,1000⟩)
  | .serviceOverpaid => interpretationOf library consumerRefundsCode consumerRefundsPlan
      .consumerRefunds .consumerRefunds consumerRefunds_every_paragraph (.serviceOverpaid ⟨1700,1300,100,true,true,true,false,true,false⟩)
  | .salesArticleClaims => interpretationOf library consumerRefundsCode consumerRefundsPlan
      .consumerRefunds .consumerRefunds consumerRefunds_every_paragraph (.salesArticleClaims energyReturn)
  | .taxOnWagerReturn => interpretationOf library consumerRefundsCode consumerRefundsPlan
      .consumerRefunds .consumerRefunds consumerRefunds_every_paragraph (.taxOnWagerReturn ⟨1250,0,500000,100000,true,false,false,false,false,false⟩)
  | .refundAuthorities => interpretationOf library consumerRefundsCode consumerRefundsPlan
      .consumerRefunds .consumerRefunds consumerRefunds_every_paragraph (.refundAuthorities 0)
  | .commodityBurden => interpretationOf library consumerRefundsCode consumerRefundsPlan
      .consumerRefunds .consumerRefunds consumerRefunds_every_paragraph (.commodityBurden ⟨75000,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true⟩)
  | .refundAllocation => interpretationOf library refundRoutingCode refundRoutingPlan
      .refundRouting .refundRouting refundRouting_every_paragraph (.refundAllocation offsetExample)
  | .abatementPeriods => interpretationOf library refundRoutingCode refundRoutingPlan
      .refundRouting .refundRouting refundRouting_every_paragraph (.abatementPeriods delayAbatement)
  | .committeeRefund => interpretationOf library refundRoutingCode refundRoutingPlan
      .refundRouting .refundRouting refundRouting_every_paragraph (.committeeRefund ⟨true,true,false,true,5100000,100000,none,⟨2025,8,1⟩⟩)
  | .tentativeAmounts => interpretationOf library refundRoutingCode refundRoutingPlan
      .refundRouting .refundRouting refundRouting_every_paragraph (.tentativeAmounts tentativeAdjustment)
  | .firstStimulus => interpretationOf library recoveryFamilyCode recoveryFamilyPlan
      .recoveryFamily .recoveryFamily recoveryFamily_every_paragraph (.firstStimulus (recoveryExample 2020))
  | .secondStimulus => interpretationOf library recoveryFamilyCode recoveryFamilyPlan
      .recoveryFamily .recoveryFamily recoveryFamily_every_paragraph (.secondStimulus (recoveryExample 2020))
  | .thirdStimulus => interpretationOf library recoveryFamilyCode recoveryFamilyPlan
      .recoveryFamily .recoveryFamily recoveryFamily_every_paragraph (.thirdStimulus (recoveryExample 2021))
  | .continuationPremium => interpretationOf library periodAwardsCode periodAwardsPlan
      .periodAwards .periodAwards periodAwards_every_paragraph (.continuationPremium cobraGrant)
  | .depositedMatch => interpretationOf library periodAwardsCode periodAwardsPlan
      .periodAwards .periodAwards periodAwards_every_paragraph (.depositedMatch planMatchClaim)

def catalog : List Code := [
  .benefitUnemployment, .energyProgramReturn, .incomeTaxRefund, .socialPayStatement, .additionalRailAmounts,
  .careBenefitsLetter, .purchasesForResale, .chargedCareCombination, .collateralTaken, .exchangeNotice,
  .federalContractNotice, .studentPayments, .acquisitionPool, .commercialCash, .donationDisposition,
  .governmentSettlement, .policyStatements, .earlyCareCopy, .transferStatement, .pensionReports,
  .healthSupplyNotice, .largeHealthNotice, .separatedVesting, .pensionMergerTime, .planValuation,
  .fringeReport, .insuredWorkforce, .marketRepayment, .foreignControlReport, .officerHolding,
  .foreignOwnedReport, .outboundNotice, .foreignUSReport, .foreignAccountAssets, .interestDisclosure,
  .affectedTrust, .directPropertyInvestment, .passportNoticeDue, .largeOverseasGift, .exitingPerson,
  .settlementCorporation, .estateBasisCopy, .fiduciaryReferences, .closingCorporation, .brokerAmounts,
  .coveredTransfer, .organizationBasis, .taxableAcquisition, .filingDestination, .conventionSecrecy,
  .statisticsRelease, .identifierNotice, .appealNotice, .overridingTreaty, .purchasedContribution,
  .prisonListDue, .inspectingExempt, .determinationDates, .confidentialityReview, .payOnDemand,
  .employerQuarter, .agreementPrice, .postponeTax, .delayedRemainder, .anticipatedLoss,
  .recoveredInstallments, .estateFirmPayment, .exciseDueDay, .disasterDemand, .contactBar,
  .certifiedSupport, .contractRecovery, .complianceOutlay, .commercialPayment, .paymentReceipts,
  .initialNotice, .supplementMaterial, .assessmentAuthorities, .mailDeficiency, .petitionLimits,
  .redetermineMore, .finalCourtAmount, .proceduralCrossReferences, .lienReview, .hearingLevy,
  .levyMaximum, .exemptionLevy, .securityPriority, .tenYearPledge, .dischargeOptions,
  .wrongfulLienError, .otherLienStatutes, .enterpriseSecurity, .specialUsePledge, .refusalAmounts,
  .auctionTiming, .perishableAuction, .redemptionDeadline, .deedAfterLevy, .seizedTitle,
  .foreclosureRecord, .collectionDistribution, .wrongfulReversal, .levyCitations, .stockDecline,
  .serviceOverpaid, .salesArticleClaims, .taxOnWagerReturn, .refundAuthorities, .commodityBurden,
  .refundAllocation, .abatementPeriods, .committeeRefund, .tentativeAmounts, .firstStimulus,
  .secondStimulus, .thirdStimulus, .continuationPremium, .depositedMatch]
end TaxLaw.BusinessCreditsSpecialNoticesLaw

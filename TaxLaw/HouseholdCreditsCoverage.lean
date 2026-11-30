import TaxLaw.HouseholdCreditsRules
namespace TaxLaw.HouseholdCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)

def adviserSanctionCode : AdviserPenalty → Code
  | .adviserFailureIRS .. => .adviserFailureIRS
  | .adviserFailureFTB .. => .adviserFailureFTB

theorem adviserSanction_every_paragraph (x : AdviserPenalty) :
    coveredRows (filingFailurePlan x) (adviserSanctionCode x).words ∧
    consequence ⟨adviserSanctionCode x,some true,.adviserSanction x⟩ = .effect (.adviserSanction (decidePlan (filingFailurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def listDisclosureCode : ListDuty → Code
  | .listIRS .. => .listIRS
  | .listFTB .. => .listFTB

theorem listDisclosure_every_paragraph (x : ListDuty) :
    coveredRows (listPlan x) (listDisclosureCode x).words ∧
    consequence ⟨listDisclosureCode x,some true,.listDisclosure x⟩ = .effect (.listDisclosure (decidePlan (listPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def disclosureDutyCode : DisclosureDuty → Code
  | .taxpayerReport .. => .taxpayerReport
  | .adviserUS .. => .adviserUS
  | .adviserCA .. => .adviserCA

theorem disclosureDuty_every_paragraph (x : DisclosureDuty) :
    coveredRows (disclosurePlan x) (disclosureDutyCode x).words ∧
    consequence ⟨disclosureDutyCode x,some true,.disclosureDuty x⟩ = .effect (.disclosureDuty (decidePlan (disclosurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cleanVehicleTermsCode : VehicleQuestion → Code
  | .drivenPreviously .. => .drivenPreviously
  | .factorySale .. => .factorySale

theorem cleanVehicleTerms_every_paragraph (x : VehicleQuestion) :
    coveredRows (cleanVehicle x) (cleanVehicleTermsCode x).words ∧
    consequence ⟨cleanVehicleTermsCode x,some true,.cleanVehicleTerms x⟩ = .effect (.cleanVehicleTerms (decidePlan (cleanVehicle x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def procedureScopeCode : ProcedureQuestions → Code
  | .coveredParts .. => .coveredParts
  | .incomeWords .. => .incomeWords
  | .sameDocuments .. => .sameDocuments
  | .employeeRule .. => .employeeRule
  | .withholdingIdentity .. => .withholdingIdentity
  | .machineReturn .. => .machineReturn
  | .holiday7503 .. => .holiday7503
  | .continuation93 .. => .continuation93
  | .accruedRights .. => .accruedRights
  | .priorIncomeRule .. => .priorIncomeRule
  | .changeInAct .. => .changeInAct
  | .relatedAuthority .. => .relatedAuthority

theorem procedureScope_every_paragraph (x : ProcedureQuestions) :
    coveredRows (interpretedProcedure x) (procedureScopeCode x).words ∧
    consequence ⟨procedureScopeCode x,some true,.procedureScope x⟩ = .effect (.procedureScope (decidePlan (interpretedProcedure x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cleanSystemCode : Residential → Code
  | .cleanProperty .. => .cleanProperty

theorem cleanSystem_every_paragraph (x : Residential) :
    coveredRows (residential x) (cleanSystemCode x).words ∧
    consequence ⟨cleanSystemCode x,some true,.cleanSystem x⟩ = .effect (.cleanSystem (decidePlan (residential x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def imputedRecoveryCode : Recovery → Code
  | .collection6232 .. => .collection6232
  | .interest6233 .. => .interest6233

theorem imputedRecovery_every_paragraph (x : Recovery) :
    coveredRows (recoveryPlan x) (imputedRecoveryCode x).words ∧
    consequence ⟨imputedRecoveryCode x,some true,.imputedRecovery x⟩ = .effect (.imputedRecovery (decidePlan (recoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyEVCode : Commercial → Code
  | .fleetCredit .. => .fleetCredit

theorem companyEV_every_paragraph (x : Commercial) :
    coveredRows (truckPlan x) (companyEVCode x).words ∧
    consequence ⟨companyEVCode x,some true,.companyEV x⟩ = .effect (.companyEV (decidePlan (truckPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deficiencyRebateCode : DeficiencyQuery → Code
  | .deficiencyIRS .. => .deficiencyIRS

theorem deficiencyRebate_every_paragraph (x : DeficiencyQuery) :
    coveredRows (deficiencyPlan x) (deficiencyRebateCode x).words ∧
    consequence ⟨deficiencyRebateCode x,some true,.deficiencyRebate x⟩ = .effect (.deficiencyRebate (decidePlan (deficiencyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ftbCommunicationCode : FTBNotice → Code
  | .lastAddress .. => .lastAddress
  | .secureFolder .. => .secureFolder

theorem ftbCommunication_every_paragraph (x : FTBNotice) :
    coveredRows (notice18416 x) (ftbCommunicationCode x).words ∧
    consequence ⟨ftbCommunicationCode x,some true,.ftbCommunication x⟩ = .effect (.ftbCommunication (decidePlan (notice18416 x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def efficiencyItemCode : Insulation → Code
  | .efficientDwelling .. => .efficientDwelling

theorem efficiencyItem_every_paragraph (x : Insulation) :
    coveredRows (efficiencyPlan x) (efficiencyItemCode x).words ∧
    consequence ⟨efficiencyItemCode x,some true,.efficiencyItem x⟩ = .effect (.efficiencyItem (decidePlan (efficiencyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def corporateK1Code : CorporateReports → Code
  | .k1Federal .. => .k1Federal
  | .k1State .. => .k1State
  | .chapterChange .. => .chapterChange
  | .extendCorpCA .. => .extendCorpCA
  | .corporateBankruptcy .. => .corporateBankruptcy

theorem corporateK1_every_paragraph (x : CorporateReports) :
    coveredRows (returnsForEntities x) (corporateK1Code x).words ∧
    consequence ⟨corporateK1Code x,some true,.corporateK1 x⟩ = .effect (.corporateK1 (decidePlan (returnsForEntities x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def changesOnStateAuditCode : AuditInTwoPlaces → Code
  | .auditReportCA .. => .auditReportCA

theorem changesOnStateAudit_every_paragraph (x : AuditInTwoPlaces) :
    coveredRows (auditCaliforniaPlan x) (changesOnStateAuditCode x).words ∧
    consequence ⟨changesOnStateAuditCode x,some true,.changesOnStateAudit x⟩ = .effect (.changesOnStateAudit (decidePlan (auditCaliforniaPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def partnershipLitigationCode : AuditLimitCases → Code
  | .noticeDelivery .. => .noticeDelivery
  | .petitionCourt .. => .petitionCourt
  | .auditLastDay .. => .auditLastDay

theorem partnershipLitigation_every_paragraph (x : AuditLimitCases) :
    coveredRows (limitationPlan x) (partnershipLitigationCode x).words ∧
    consequence ⟨partnershipLitigationCode x,some true,.partnershipLitigation x⟩ = .effect (.partnershipLitigation (decidePlan (limitationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def penaltyCollectionCode : FraudOrProcedure → Code
  | .civilFraud .. => .civilFraud
  | .collectPenalty .. => .collectPenalty

theorem penaltyCollection_every_paragraph (x : FraudOrProcedure) :
    coveredRows (fraudProcedurePlan x) (penaltyCollectionCode x).words ∧
    consequence ⟨penaltyCollectionCode x,some true,.penaltyCollection x⟩ = .effect (.penaltyCollection (decidePlan (fraudProcedurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def charityDisclosureCode : EventDisclosure → Code
  | .benefitStatement .. => .benefitStatement
  | .missingDonorStatement .. => .missingDonorStatement

theorem charityDisclosure_every_paragraph (x : EventDisclosure) :
    coveredRows (fundraisingPlan x) (charityDisclosureCode x).words ∧
    consequence ⟨charityDisclosureCode x,some true,.charityDisclosure x⟩ = .effect (.charityDisclosure (decidePlan (fundraisingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def reviewYearAggregateCode : ImputedPayment → Code
  | .payInAdjustmentYear .. => .payInAdjustmentYear

theorem reviewYearAggregate_every_paragraph (x : ImputedPayment) :
    coveredRows (imputedPlan x) (reviewYearAggregateCode x).words ∧
    consequence ⟨reviewYearAggregateCode x,some true,.reviewYearAggregate x⟩ = .effect (.reviewYearAggregate (decidePlan (imputedPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeAccuracyCode : Inaccuracy → Code
  | .ordinaryIRS .. => .ordinaryIRS
  | .ordinaryFTB .. => .ordinaryFTB
  | .teacherCreditPeriod .. => .teacherCreditPeriod

theorem incomeAccuracy_every_paragraph (x : Inaccuracy) :
    coveredRows (accuracyPlan x) (incomeAccuracyCode x).words ∧
    consequence ⟨incomeAccuracyCode x,some true,.incomeAccuracy x⟩ = .effect (.incomeAccuracy (decidePlan (accuracyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def memberConsentCode : LLCReporting → Code
  | .return568 .. => .return568

theorem memberConsent_every_paragraph (x : LLCReporting) :
    coveredRows (memberReturnPlan x) (memberConsentCode x).words ∧
    consequence ⟨memberConsentCode x,some true,.memberConsent x⟩ = .effect (.memberConsent (decidePlan (memberReturnPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def whoPaysAdjustmentCode : AdjustmentRequest → Code
  | .pushToPartners .. => .pushToPartners
  | .requestAdjustment .. => .requestAdjustment

theorem whoPaysAdjustment_every_paragraph (x : AdjustmentRequest) :
    coveredRows (whoPaysPlan x) (whoPaysAdjustmentCode x).words ∧
    consequence ⟨whoPaysAdjustmentCode x,some true,.whoPaysAdjustment x⟩ = .effect (.whoPaysAdjustment (decidePlan (whoPaysPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def scheduleCreditCode : Older → Code
  | .ageOrDisability .. => .ageOrDisability

theorem scheduleCredit_every_paragraph (x : Older) :
    coveredRows (agePlan x) (scheduleCreditCode x).words ∧
    consequence ⟨scheduleCreditCode x,some true,.scheduleCredit x⟩ = .effect (.scheduleCredit (decidePlan (agePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def omittedTransactionCode : DisclosurePenalty → Code
  | .missing8886 .. => .missing8886
  | .missingFTB .. => .missingFTB

theorem omittedTransaction_every_paragraph (x : DisclosurePenalty) :
    coveredRows (nondisclosurePlan x) (omittedTransactionCode x).words ∧
    consequence ⟨omittedTransactionCode x,some true,.omittedTransaction x⟩ = .effect (.omittedTransaction (decidePlan (nondisclosurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ownerCountFineCode : LateEntity → Code
  | .partnershipMonths .. => .partnershipMonths
  | .shareholderMonths .. => .shareholderMonths
  | .statePartnerMonths .. => .statePartnerMonths
  | .stateHolderMonths .. => .stateHolderMonths

theorem ownerCountFine_every_paragraph (x : LateEntity) :
    coveredRows (entityFinePlan x) (ownerCountFineCode x).words ∧
    consequence ⟨ownerCountFineCode x,some true,.ownerCountFine x⟩ = .effect (.ownerCountFine (decidePlan (entityFinePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ownerStatementsDutyCode : PartnershipReturn → Code
  | .statements6031 .. => .statements6031
  | .distribute565 .. => .distribute565

theorem ownerStatementsDuty_every_paragraph (x : PartnershipReturn) :
    coveredRows (partnershipPlan x) (ownerStatementsDutyCode x).words ∧
    consequence ⟨ownerStatementsDutyCode x,some true,.ownerStatementsDuty x⟩ = .effect (.ownerStatementsDuty (decidePlan (partnershipPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def auditElectionCode : PartnershipAction → Code
  | .centralized .. => .centralized
  | .partnerK1 .. => .partnerK1
  | .soleVoice .. => .soleVoice

theorem auditElection_every_paragraph (x : PartnershipAction) :
    coveredRows (annualRegime x) (auditElectionCode x).words ∧
    consequence ⟨auditElectionCode x,some true,.auditElection x⟩ = .effect (.auditElection (decidePlan (annualRegime x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def disputedAmountCode : DisputedItems → Code
  | .reportableShortUS .. => .reportableShortUS
  | .reportableShortCA .. => .reportableShortCA
  | .lacksSubstance .. => .lacksSubstance

theorem disputedAmount_every_paragraph (x : DisputedItems) :
    coveredRows (penaltyForDispute x) (disputedAmountCode x).words ∧
    consequence ⟨disputedAmountCode x,some true,.disputedAmount x⟩ = .effect (.disputedAmount (decidePlan (penaltyForDispute x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def causeAndGoodFaithCode : PenaltyDefense → Code
  | .reasonableDefense .. => .reasonableDefense

theorem causeAndGoodFaith_every_paragraph (x : PenaltyDefense) :
    coveredRows (defensePlan x) (causeAndGoodFaithCode x).words ∧
    consequence ⟨causeAndGoodFaithCode x,some true,.causeAndGoodFaith x⟩ = .effect (.causeAndGoodFaith (decidePlan (defensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def portCreditCode : RefuelQuestion → Code
  | .refillPort .. => .refillPort

theorem portCredit_every_paragraph (x : RefuelQuestion) :
    coveredRows (stationPlan x) (portCreditCode x).words ∧
    consequence ⟨portCreditCode x,some true,.portCredit x⟩ = .effect (.portCredit (decidePlan (stationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def newStateLawCode : FirstYearCases → Code
  | .newProgram .. => .newProgram
  | .cureWatersEdge .. => .cureWatersEdge

theorem newStateLaw_every_paragraph (x : FirstYearCases) :
    coveredRows (firstRelief x) (newStateLawCode x).words ∧
    consequence ⟨newStateLawCode x,some true,.newStateLaw x⟩ = .effect (.newStateLaw (decidePlan (firstRelief x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def thirdPartyPaymentCode : ThirdPartyPayment → Code
  | .wageLenderUS .. => .wageLenderUS
  | .wageLenderCA .. => .wageLenderCA
  | .successorOfPayer .. => .successorOfPayer

theorem thirdPartyPayment_every_paragraph (x : ThirdPartyPayment) :
    coveredRows (thirdPartyPlan x) (thirdPartyPaymentCode x).words ∧
    consequence ⟨thirdPartyPaymentCode x,some true,.thirdPartyPayment x⟩ = .effect (.thirdPartyPayment (decidePlan (thirdPartyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualSaverCode : RetirementQuestions → Code
  | .retirementSavings .. => .retirementSavings

theorem annualSaver_every_paragraph (x : RetirementQuestions) :
    coveredRows (statutorySaver x) (annualSaverCode x).words ∧
    consequence ⟨annualSaverCode x,some true,.annualSaver x⟩ = .effect (.annualSaver (decidePlan (statutorySaver x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incidentsAuditCode : Incidentals → Code
  | .otherAuditRules .. => .otherAuditRules

theorem incidentsAudit_every_paragraph (x : Incidentals) :
    coveredRows (partnershipScopePlan x) (incidentsAuditCode x).words ∧
    consequence ⟨incidentsAuditCode x,some true,.incidentsAudit x⟩ = .effect (.incidentsAudit (decidePlan (partnershipScopePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def paymentSourceCode : PaymentInstruction → Code
  | .payeeIdentification .. => .payeeIdentification
  | .wageTable .. => .wageTable
  | .backupPayment .. => .backupPayment
  | .calendarChange .. => .calendarChange
  | .certificateReview .. => .certificateReview
  | .refundRouting .. => .refundRouting
  | .serveState .. => .serveState

theorem paymentSource_every_paragraph (x : PaymentInstruction) :
    coveredRows (paymentPlan x) (paymentSourceCode x).words ∧
    consequence ⟨paymentSourceCode x,some true,.paymentSource x⟩ = .effect (.paymentSource (decidePlan (paymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def boatsAndCooperativesCode : OtherStatement → Code
  | .boatIRS .. => .boatIRS
  | .boatFTB .. => .boatFTB
  | .coopIRS .. => .coopIRS
  | .coopFTB .. => .coopFTB

theorem boatsAndCooperatives_every_paragraph (x : OtherStatement) :
    coveredRows (amountReporting x) (boatsAndCooperativesCode x).words ∧
    consequence ⟨boatsAndCooperativesCode x,some true,.boatsAndCooperatives x⟩ = .effect (.boatsAndCooperatives (decidePlan (amountReporting x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def payBoostCode : PaySection → Code
  | .tippedOccupation .. => .tippedOccupation
  | .premiumWork .. => .premiumWork

theorem payBoost_every_paragraph (x : PaySection) :
    coveredRows (assessExtra x) (payBoostCode x).words ∧
    consequence ⟨payBoostCode x,some true,.payBoost x⟩ = .effect (.payBoost (decidePlan (assessExtra x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateReportsCode : SpecialReport → Code
  | .checkCashing .. => .checkCashing
  | .wageCollection .. => .wageCollection
  | .interestInState .. => .interestInState
  | .agencyContracts .. => .agencyContracts
  | .originalIssue .. => .originalIssue

theorem stateReports_every_paragraph (x : SpecialReport) :
    coveredRows (reportsToState x) (stateReportsCode x).words ∧
    consequence ⟨stateReportsCode x,some true,.stateReports x⟩ = .effect (.stateReports (decidePlan (reportsToState x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def beneficiariesAndTrustCode : TrustInformation → Code
  | .federalTrustDetail .. => .federalTrustDetail
  | .stateTrustDetail .. => .stateTrustDetail
  | .federalOwnerDetail .. => .federalOwnerDetail
  | .stateOwnerDetail .. => .stateOwnerDetail

theorem beneficiariesAndTrust_every_paragraph (x : TrustInformation) :
    coveredRows (beneficiaryPlan x) (beneficiariesAndTrustCode x).words ∧
    consequence ⟨beneficiariesAndTrustCode x,some true,.beneficiariesAndTrust x⟩ = .effect (.beneficiariesAndTrust (decidePlan (beneficiaryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def lateAdviseeListCode : ListPenalty → Code
  | .lateListIRS .. => .lateListIRS
  | .lateListFTB .. => .lateListFTB

theorem lateAdviseeList_every_paragraph (x : ListPenalty) :
    coveredRows (lateListPlan x) (lateAdviseeListCode x).words ∧
    consequence ⟨lateAdviseeListCode x,some true,.lateAdviseeList x⟩ = .effect (.lateAdviseeList (decidePlan (lateListPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def levyNoticeCode : WithholdOrder → Code
  | .personalProperty .. => .personalProperty
  | .electronicBank .. => .electronicBank
  | .successivePayments .. => .successivePayments
  | .unremittedAmount .. => .unremittedAmount
  | .missingEmployer .. => .missingEmployer
  | .agentRemittance .. => .agentRemittance

theorem levyNotice_every_paragraph (x : WithholdOrder) :
    coveredRows (levyPlan x) (levyNoticeCode x).words ∧
    consequence ⟨levyNoticeCode x,some true,.levyNotice x⟩ = .effect (.levyNotice (decidePlan (levyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .adviserFailureIRS => interpretationOf library adviserSanctionCode filingFailurePlan
      .adviserSanction .adviserSanction adviserSanction_every_paragraph (.adviserFailureIRS (overdueAdviser true false))
  | .adviserFailureFTB => interpretationOf library adviserSanctionCode filingFailurePlan
      .adviserSanction .adviserSanction adviserSanction_every_paragraph (.adviserFailureFTB (overdueAdviser true false))
  | .listIRS => interpretationOf library listDisclosureCode listPlan
      .listDisclosure .listDisclosure listDisclosure_every_paragraph (.listIRS (stateRecipientAdviser 2500100) true true none)
  | .listFTB => interpretationOf library listDisclosureCode listPlan
      .listDisclosure .listDisclosure listDisclosure_every_paragraph (.listFTB (stateRecipientAdviser 2500100) julyListing [] true none)
  | .taxpayerReport => interpretationOf library disclosureDutyCode disclosurePlan
      .disclosureDuty .disclosureDuty disclosureDuty_every_paragraph (.taxpayerReport ftbOnly .personal true true true)
  | .adviserUS => interpretationOf library disclosureDutyCode disclosurePlan
      .disclosureDuty .disclosureDuty disclosureDuty_every_paragraph (.adviserUS (stateRecipientAdviser 2500100) julyListing [])
  | .adviserCA => interpretationOf library disclosureDutyCode disclosurePlan
      .disclosureDuty .disclosureDuty disclosureDuty_every_paragraph (.adviserCA (stateRecipientAdviser 2500100) julyListing [] false)
  | .drivenPreviously => interpretationOf library cleanVehicleTermsCode cleanVehicle
      .cleanVehicleTerms .cleanVehicleTerms cleanVehicleTerms_every_paragraph (.drivenPreviously (handover true) firstUsed)
  | .factorySale => interpretationOf library cleanVehicleTermsCode cleanVehicle
      .cleanVehicleTerms .cleanVehicleTerms cleanVehicleTerms_every_paragraph (.factorySale (factoryOrder false) madeAtThreshold false)
  | .coveredParts => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.coveredParts .personal false)
  | .incomeWords => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.incomeWords .personal .fiduciary false)
  | .sameDocuments => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.sameDocuments .personal true)
  | .employeeRule => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.employeeRule true true)
  | .withholdingIdentity => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.withholdingIdentity true true)
  | .machineReturn => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.machineReturn true true true)
  | .holiday7503 => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.holiday7503 .personal true)
  | .continuation93 => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.continuation93 true)
  | .accruedRights => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.accruedRights true true)
  | .priorIncomeRule => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.priorIncomeRule true true)
  | .changeInAct => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.changeInAct (sameAct .taxComputationCreditPenaltyOrAddition))
  | .relatedAuthority => interpretationOf library procedureScopeCode interpretedProcedure
      .procedureScope .procedureScope procedureScope_every_paragraph (.relatedAuthority true true)
  | .cleanProperty => interpretationOf library cleanSystemCode residential
      .cleanSystem .cleanSystem cleanSystem_every_paragraph (.cleanProperty (batteryTest 3000 8000))
  | .collection6232 => interpretationOf library imputedRecoveryCode recoveryPlan
      .imputedRecovery .imputedRecovery imputedRecovery_every_paragraph (.collection6232 (collectTiers 12))
  | .interest6233 => interpretationOf library imputedRecoveryCode recoveryPlan
      .imputedRecovery .imputedRecovery imputedRecovery_every_paragraph (.interest6233 paidBeforeYearEnd)
  | .fleetCredit => interpretationOf library companyEVCode truckPlan
      .companyEV .companyEV companyEV_every_paragraph (.fleetCredit (largeVehicle 14000 15000))
  | .deficiencyIRS => interpretationOf library deficiencyRebateCode deficiencyPlan
      .deficiencyRebate .deficiencyRebate deficiencyRebate_every_paragraph (.deficiencyIRS excessRefund6211)
  | .lastAddress => interpretationOf library ftbCommunicationCode notice18416
      .ftbCommunication .ftbCommunication ftbCommunication_every_paragraph (.lastAddress ⟨true,false,true,true,false,false,false⟩)
  | .secureFolder => interpretationOf library ftbCommunicationCode notice18416
      .ftbCommunication .ftbCommunication ftbCommunication_every_paragraph (.secureFolder ⟨true,true,true,true,false,true⟩)
  | .efficientDwelling => interpretationOf library efficiencyItemCode efficiencyPlan
      .efficiencyItem .efficiencyItem efficiencyItem_every_paragraph (.efficientDwelling (lineBreakers true))
  | .k1Federal => interpretationOf library corporateK1Code returnsForEntities
      .corporateK1 .corporateK1 corporateK1_every_paragraph (.k1Federal (sExample true))
  | .k1State => interpretationOf library corporateK1Code returnsForEntities
      .corporateK1 .corporateK1 corporateK1_every_paragraph (.k1State (sExample true))
  | .chapterChange => interpretationOf library corporateK1Code returnsForEntities
      .corporateK1 .corporateK1 corporateK1_every_paragraph (.chapterChange true [(⟨2025,4,1⟩,36000,1300,0)])
  | .extendCorpCA => interpretationOf library corporateK1Code returnsForEntities
      .corporateK1 .corporateK1 corporateK1_every_paragraph (.extendCorpCA (companyTime 3))
  | .corporateBankruptcy => interpretationOf library corporateK1Code returnsForEntities
      .corporateK1 .corporateK1 corporateK1_every_paragraph (.corporateBankruptcy .trusteeTitle11 true true)
  | .auditReportCA => interpretationOf library changesOnStateAuditCode auditCaliforniaPlan
      .changesOnStateAudit .changesOnStateAudit changesOnStateAudit_every_paragraph (.auditReportCA pushedInState)
  | .noticeDelivery => interpretationOf library partnershipLitigationCode limitationPlan
      .partnershipLitigation .partnershipLitigation partnershipLitigation_every_paragraph (.noticeDelivery (noticeNearLimit 1))
  | .petitionCourt => interpretationOf library partnershipLitigationCode limitationPlan
      .partnershipLitigation .partnershipLitigation partnershipLitigation_every_paragraph (.petitionCourt (missedDeposit .taxCourt))
  | .auditLastDay => interpretationOf library partnershipLitigationCode limitationPlan
      .partnershipLitigation .partnershipLitigation partnershipLitigation_every_paragraph (.auditLastDay nearLimit)
  | .civilFraud => interpretationOf library penaltyCollectionCode fraudProcedurePlan
      .penaltyCollection .penaltyCollection penaltyCollection_every_paragraph (.civilFraud (spouseReview false))
  | .collectPenalty => interpretationOf library penaltyCollectionCode fraudProcedurePlan
      .penaltyCollection .penaltyCollection penaltyCollection_every_paragraph (.collectPenalty ⟨.filing6651,true,25000,8000,false⟩)
  | .benefitStatement => interpretationOf library charityDisclosureCode fundraisingPlan
      .charityDisclosure .charityDisclosure charityDisclosure_every_paragraph (.benefitStatement (benefitDinner false 8))
  | .missingDonorStatement => interpretationOf library charityDisclosureCode fundraisingPlan
      .charityDisclosure .charityDisclosure charityDisclosure_every_paragraph (.missingDonorStatement twoDinners)
  | .payInAdjustmentYear => interpretationOf library reviewYearAggregateCode imputedPlan
      .reviewYearAggregate .reviewYearAggregate reviewYearAggregate_every_paragraph (.payInAdjustmentYear (oneOwnerMore 1) (shiftedProfit 1))
  | .ordinaryIRS => interpretationOf library incomeAccuracyCode accuracyPlan
      .incomeAccuracy .incomeAccuracy incomeAccuracy_every_paragraph (.ordinaryIRS grossAndCareless)
  | .ordinaryFTB => interpretationOf library incomeAccuracyCode accuracyPlan
      .incomeAccuracy .incomeAccuracy incomeAccuracy_every_paragraph (.ordinaryFTB grossAndCareless none)
  | .teacherCreditPeriod => interpretationOf library incomeAccuracyCode accuracyPlan
      .incomeAccuracy .incomeAccuracy incomeAccuracy_every_paragraph (.teacherCreditPeriod (educationAdjustment 2000))
  | .return568 => interpretationOf library memberConsentCode memberReturnPlan
      .memberConsent .memberConsent memberConsent_every_paragraph (.return568 twoNonresidents)
  | .pushToPartners => interpretationOf library whoPaysAdjustmentCode whoPaysPlan
      .whoPaysAdjustment .whoPaysAdjustment whoPaysAdjustment_every_paragraph (.pushToPartners (statementSent 45) bba2025)
  | .requestAdjustment => interpretationOf library whoPaysAdjustmentCode whoPaysPlan
      .whoPaysAdjustment .whoPaysAdjustment whoPaysAdjustment_every_paragraph (.requestAdjustment (correctionAfterNotice false))
  | .ageOrDisability => interpretationOf library scheduleCreditCode agePlan
      .scheduleCredit .scheduleCredit scheduleCredit_every_paragraph (.ageOrDisability TaxLaw.Subclauses.jesse)
  | .missing8886 => interpretationOf library omittedTransactionCode nondisclosurePlan
      .omittedTransaction .omittedTransaction omittedTransaction_every_paragraph (.missing8886 (highReduction 20000100))
  | .missingFTB => interpretationOf library omittedTransactionCode nondisclosurePlan
      .omittedTransaction .omittedTransaction omittedTransaction_every_paragraph (.missingFTB (highReduction 20000100))
  | .partnershipMonths => interpretationOf library ownerCountFineCode entityFinePlan
      .ownerCountFine .ownerCountFine ownerCountFine_every_paragraph (.partnershipMonths (shortStatement 13))
  | .shareholderMonths => interpretationOf library ownerCountFineCode entityFinePlan
      .ownerCountFine .ownerCountFine ownerCountFine_every_paragraph (.shareholderMonths (shortStatement 13))
  | .statePartnerMonths => interpretationOf library ownerCountFineCode entityFinePlan
      .ownerCountFine .ownerCountFine ownerCountFine_every_paragraph (.statePartnerMonths (shortStatement 13))
  | .stateHolderMonths => interpretationOf library ownerCountFineCode entityFinePlan
      .ownerCountFine .ownerCountFine ownerCountFine_every_paragraph (.stateHolderMonths (shortStatement 13))
  | .statements6031 => interpretationOf library ownerStatementsDutyCode partnershipPlan
      .ownerStatementsDuty .ownerStatementsDuty ownerStatementsDuty_every_paragraph (.statements6031 (nonregisteredSourceLLC true) (latePartnerChange 31))
  | .distribute565 => interpretationOf library ownerStatementsDutyCode partnershipPlan
      .ownerStatementsDuty .ownerStatementsDuty ownerStatementsDuty_every_paragraph (.distribute565 (nonregisteredSourceLLC true))
  | .centralized => interpretationOf library auditElectionCode annualRegime
      .auditElection .auditElection auditElection_every_paragraph (.centralized (oneOwnerMore 1) true false)
  | .partnerK1 => interpretationOf library auditElectionCode annualRegime
      .auditElection .auditElection auditElection_every_paragraph (.partnerK1 (oneOwnerMore 1) ⟨true,true,false,true,true,true,true,false⟩ 2025 true true)
  | .soleVoice => interpretationOf library auditElectionCode annualRegime
      .auditElection .auditElection auditElection_every_paragraph (.soleVoice (oneOwnerMore 1) true true true true true)
  | .reportableShortUS => interpretationOf library disputedAmountCode penaltyForDispute
      .disputedAmount .disputedAmount disputedAmount_every_paragraph (.reportableShortUS (companyControversy true) (corpShortfall 1500001))
  | .reportableShortCA => interpretationOf library disputedAmountCode penaltyForDispute
      .disputedAmount .disputedAmount disputedAmount_every_paragraph (.reportableShortCA (companyControversy true) (corpShortfall 1500001))
  | .lacksSubstance => interpretationOf library disputedAmountCode penaltyForDispute
      .disputedAmount .disputedAmount disputedAmount_every_paragraph (.lacksSubstance (companyControversy true))
  | .reasonableDefense => interpretationOf library causeAndGoodFaithCode defensePlan
      .causeAndGoodFaith .causeAndGoodFaith causeAndGoodFaith_every_paragraph (.reasonableDefense misleadingWithholding weakCause)
  | .refillPort => interpretationOf library portCreditCode stationPlan
      .portCredit .portCredit portCredit_every_paragraph (.refillPort (chargeVan true))
  | .newProgram => interpretationOf library newStateLawCode firstRelief
      .newStateLaw .newStateLaw newStateLaw_every_paragraph (.newProgram ⟨true,true,true,true,true,true,true,true,false,true,true,3,true,true⟩ ⟨true,true,true,false,78000,42000⟩)
  | .cureWatersEdge => interpretationOf library newStateLawCode firstRelief
      .newStateLaw .newStateLaw newStateLaw_every_paragraph (.cureWatersEdge true true true true 2025 true)
  | .wageLenderUS => interpretationOf library thirdPartyPaymentCode thirdPartyPlan
      .thirdPartyPayment .thirdPartyPayment thirdPartyPayment_every_paragraph (.wageLenderUS (thirdPartyMoney false))
  | .wageLenderCA => interpretationOf library thirdPartyPaymentCode thirdPartyPlan
      .thirdPartyPayment .thirdPartyPayment thirdPartyPayment_every_paragraph (.wageLenderCA (thirdPartyMoney false))
  | .successorOfPayer => interpretationOf library thirdPartyPaymentCode thirdPartyPlan
      .thirdPartyPayment .thirdPartyPayment thirdPartyPayment_every_paragraph (.successorOfPayer unansweredRequest)
  | .retirementSavings => interpretationOf library annualSaverCode statutorySaver
      .annualSaver .annualSaver annualSaver_every_paragraph (.retirementSavings (transitionDistribution true))
  | .otherAuditRules => interpretationOf library incidentsAuditCode partnershipScopePlan
      .incidentsAudit .incidentsAudit incidentsAudit_every_paragraph (.otherAuditRules foreignTier)
  | .payeeIdentification => interpretationOf library paymentSourceCode paymentPlan
      .paymentSource .paymentSource paymentSource_every_paragraph (.payeeIdentification true true)
  | .wageTable => interpretationOf library paymentSourceCode paymentPlan
      .paymentSource .paymentSource paymentSource_every_paragraph (.wageTable (supplementalPay .bonus))
  | .backupPayment => interpretationOf library paymentSourceCode paymentPlan
      .paymentSource .paymentSource paymentSource_every_paragraph (.backupPayment backupRent)
  | .calendarChange => interpretationOf library paymentSourceCode paymentPlan
      .paymentSource .paymentSource paymentSource_every_paragraph (.calendarChange 2024 2025 false)
  | .certificateReview => interpretationOf library paymentSourceCode paymentPlan
      .paymentSource .paymentSource paymentSource_every_paragraph (.certificateReview true true true true)
  | .refundRouting => interpretationOf library paymentSourceCode paymentPlan
      .paymentSource .paymentSource paymentSource_every_paragraph (.refundRouting true true)
  | .serveState => interpretationOf library paymentSourceCode paymentPlan
      .paymentSource .paymentSource paymentSource_every_paragraph (.serveState true true true true)
  | .boatIRS => interpretationOf library boatsAndCooperativesCode amountReporting
      .boatsAndCooperatives .boatsAndCooperatives boatsAndCooperatives_every_paragraph (.boatIRS 2025 (seaCrew 0))
  | .boatFTB => interpretationOf library boatsAndCooperativesCode amountReporting
      .boatsAndCooperatives .boatsAndCooperatives boatsAndCooperatives_every_paragraph (.boatFTB 2025 (seaCrew 0))
  | .coopIRS => interpretationOf library boatsAndCooperativesCode amountReporting
      .boatsAndCooperatives .boatsAndCooperatives boatsAndCooperatives_every_paragraph (.coopIRS (allocationTest 1000))
  | .coopFTB => interpretationOf library boatsAndCooperativesCode amountReporting
      .boatsAndCooperatives .boatsAndCooperatives boatsAndCooperatives_every_paragraph (.coopFTB (allocationTest 1000))
  | .tippedOccupation => interpretationOf library payBoostCode assessExtra
      .payBoost .payBoost payBoost_every_paragraph (.tippedOccupation tippedBusinesses)
  | .premiumWork => interpretationOf library payBoostCode assessExtra
      .payBoost .payBoost payBoost_every_paragraph (.premiumWork paidPremiums)
  | .checkCashing => interpretationOf library stateReportsCode reportsToState
      .stateReports .stateReports stateReports_every_paragraph (.checkCashing (severalChecks 1))
  | .wageCollection => interpretationOf library stateReportsCode reportsToState
      .stateReports .stateReports stateReports_every_paragraph (.wageCollection true)
  | .interestInState => interpretationOf library stateReportsCode reportsToState
      .stateReports .stateReports stateReports_every_paragraph (.interestInState ⟨.other,1200,0⟩)
  | .agencyContracts => interpretationOf library stateReportsCode reportsToState
      .stateReports .stateReports stateReports_every_paragraph (.agencyContracts true .contract true 2025 none)
  | .originalIssue => interpretationOf library stateReportsCode reportsToState
      .stateReports .stateReports stateReports_every_paragraph (.originalIssue true true)
  | .federalTrustDetail => interpretationOf library beneficiariesAndTrustCode beneficiaryPlan
      .beneficiariesAndTrust .beneficiariesAndTrust beneficiariesAndTrust_every_paragraph (.federalTrustDetail charitableExample)
  | .stateTrustDetail => interpretationOf library beneficiariesAndTrustCode beneficiaryPlan
      .beneficiariesAndTrust .beneficiariesAndTrust beneficiariesAndTrust_every_paragraph (.stateTrustDetail charitableExample)
  | .federalOwnerDetail => interpretationOf library beneficiariesAndTrustCode beneficiaryPlan
      .beneficiariesAndTrust .beneficiariesAndTrust beneficiariesAndTrust_every_paragraph (.federalOwnerDetail (exampleBeneficiary false))
  | .stateOwnerDetail => interpretationOf library beneficiariesAndTrustCode beneficiaryPlan
      .beneficiariesAndTrust .beneficiariesAndTrust beneficiariesAndTrust_every_paragraph (.stateOwnerDetail (exampleBeneficiary false))
  | .lateListIRS => interpretationOf library lateAdviseeListCode lateListPlan
      .lateAdviseeList .lateAdviseeList lateAdviseeList_every_paragraph (.lateListIRS (missingList false))
  | .lateListFTB => interpretationOf library lateAdviseeListCode lateListPlan
      .lateAdviseeList .lateAdviseeList lateAdviseeList_every_paragraph (.lateListFTB (missingList false))
  | .personalProperty => interpretationOf library levyNoticeCode levyPlan
      .levyNotice .levyNotice levyNotice_every_paragraph (.personalProperty (depositOrder .firstClass) (instructionOn 5))
  | .electronicBank => interpretationOf library levyNoticeCode levyPlan
      .levyNotice .levyNotice levyNotice_every_paragraph (.electronicBank (depositOrder .electronic))
  | .successivePayments => interpretationOf library levyNoticeCode levyPlan
      .levyNotice .levyNotice levyNotice_every_paragraph (.successivePayments (successiveRents true))
  | .unremittedAmount => interpretationOf library levyNoticeCode levyPlan
      .levyNotice .levyNotice levyNotice_every_paragraph (.unremittedAmount true true 2025)
  | .missingEmployer => interpretationOf library levyNoticeCode levyPlan
      .levyNotice .levyNotice levyNotice_every_paragraph (.missingEmployer (payrollNotice false))
  | .agentRemittance => interpretationOf library levyNoticeCode levyPlan
      .levyNotice .levyNotice levyNotice_every_paragraph (.agentRemittance ⟨true,true,false,true,true,true,true,true,390,false⟩)

def catalog : List Code := [
  .adviserFailureIRS, .adviserFailureFTB,
  .listIRS, .listFTB,
  .taxpayerReport, .adviserUS, .adviserCA,
  .drivenPreviously, .factorySale,
  .coveredParts, .incomeWords, .sameDocuments, .employeeRule, .withholdingIdentity, .machineReturn, .holiday7503, .continuation93, .accruedRights, .priorIncomeRule, .changeInAct, .relatedAuthority,
  .cleanProperty,
  .collection6232, .interest6233,
  .fleetCredit,
  .deficiencyIRS,
  .lastAddress, .secureFolder,
  .efficientDwelling,
  .k1Federal, .k1State, .chapterChange, .extendCorpCA, .corporateBankruptcy,
  .auditReportCA,
  .noticeDelivery, .petitionCourt, .auditLastDay,
  .civilFraud, .collectPenalty,
  .benefitStatement, .missingDonorStatement,
  .payInAdjustmentYear,
  .ordinaryIRS, .ordinaryFTB, .teacherCreditPeriod,
  .return568,
  .pushToPartners, .requestAdjustment,
  .ageOrDisability,
  .missing8886, .missingFTB,
  .partnershipMonths, .shareholderMonths, .statePartnerMonths, .stateHolderMonths,
  .statements6031, .distribute565,
  .centralized, .partnerK1, .soleVoice,
  .reportableShortUS, .reportableShortCA, .lacksSubstance,
  .reasonableDefense,
  .refillPort,
  .newProgram, .cureWatersEdge,
  .wageLenderUS, .wageLenderCA, .successorOfPayer,
  .retirementSavings,
  .otherAuditRules,
  .payeeIdentification, .wageTable, .backupPayment, .calendarChange, .certificateReview, .refundRouting, .serveState,
  .boatIRS, .boatFTB, .coopIRS, .coopFTB,
  .tippedOccupation, .premiumWork,
  .checkCashing, .wageCollection, .interestInState, .agencyContracts, .originalIssue,
  .federalTrustDetail, .stateTrustDetail, .federalOwnerDetail, .stateOwnerDetail,
  .lateListIRS, .lateListFTB,
  .personalProperty, .electronicBank, .successivePayments, .unremittedAmount, .missingEmployer, .agentRemittance]
end TaxLaw.HouseholdCreditsLaw

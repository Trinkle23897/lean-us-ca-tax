import TaxLaw.BusinessCreditsTerritorialCreditsRules
namespace TaxLaw.BusinessCreditsTerritorialCreditsLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def territorialCreditsCode : TerritorialCreditsQuestion → Code
  | .islandEarnedCredit .. => .islandEarnedCredit
  | .advance2021 .. => .advance2021

theorem territorialCredits_every_paragraph (x : TerritorialCreditsQuestion) :
    coveredRows (territorialCreditsPlan x) (territorialCreditsCode x).words ∧
    consequence ⟨territorialCreditsCode x,some true,.territorialCredits x⟩ = .effect (.territorialCredits (decidePlan (territorialCreditsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def summonsTimingCode : SummonsTimingQuestion → Code
  | .revenueExamination .. => .revenueExamination
  | .noticeService .. => .noticeService
  | .enforceDocument .. => .enforceDocument
  | .examinationHour .. => .examinationHour
  | .soughtRecords .. => .soughtRecords
  | .witnessCostsIRS .. => .witnessCostsIRS

theorem summonsTiming_every_paragraph (x : SummonsTimingQuestion) :
    coveredRows (summonsTimingPlan x) (summonsTimingCode x).words ∧
    consequence ⟨summonsTimingCode x,some true,.summonsTiming x⟩ = .effect (.summonsTiming (decidePlan (summonsTimingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyRemediesCode : AgencyRemediesQuestion → Code
  | .districtSurvey .. => .districtSurvey
  | .taxedPremises .. => .taxedPremises
  | .officialFinancialAudit .. => .officialFinancialAudit
  | .examinationLinks .. => .examinationLinks
  | .revenueDistrict .. => .revenueDistrict
  | .treasuryCertification .. => .treasuryCertification
  | .whistleblowerRemedy .. => .whistleblowerRemedy
  | .stateAgencyExpense .. => .stateAgencyExpense

theorem agencyRemedies_every_paragraph (x : AgencyRemediesQuestion) :
    coveredRows (agencyRemediesPlan x) (agencyRemediesCode x).words ∧
    consequence ⟨agencyRemediesCode x,some true,.agencyRemedies x⟩ = .effect (.agencyRemedies (decidePlan (agencyRemediesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def protectedReviewsCode : ProtectedReviewsQuestion → Code
  | .churchLimit .. => .churchLimit
  | .softwareDuties .. => .softwareDuties

theorem protectedReviews_every_paragraph (x : ProtectedReviewsQuestion) :
    coveredRows (protectedReviewsPlan x) (protectedReviewsCode x).words ∧
    consequence ⟨protectedReviewsCode x,some true,.protectedReviews x⟩ = .effect (.protectedReviews (decidePlan (protectedReviewsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def islandAccountsCode : IslandAccountsQuestion → Code
  | .islandAssessment .. => .islandAssessment
  | .rumRemittance .. => .rumRemittance
  | .islandDestination .. => .islandDestination
  | .islandIncomeAccount .. => .islandIncomeAccount
  | .islandReference .. => .islandReference

theorem islandAccounts_every_paragraph (x : IslandAccountsQuestion) :
    coveredRows (islandAccountsPlan x) (islandAccountsCode x).words ∧
    consequence ⟨islandAccountsCode x,some true,.islandAccounts x⟩ = .effect (.islandAccounts (decidePlan (islandAccountsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def committeeInquiryCode : CommitteeInquiryQuestion → Code
  | .selectCommittee .. => .selectCommittee
  | .committeeProceedings .. => .committeeProceedings
  | .committeeDuties .. => .committeeDuties
  | .directCommitteeData .. => .directCommitteeData

theorem committeeInquiry_every_paragraph (x : CommitteeInquiryQuestion) :
    coveredRows (committeeInquiryPlan x) (committeeInquiryCode x).words ∧
    consequence ⟨committeeInquiryCode x,some true,.committeeInquiry x⟩ = .effect (.committeeInquiry (decidePlan (committeeInquiryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def electionFundingCode : ElectionFundingQuestion → Code
  | .ticketTerms .. => .ticketTerms
  | .ticketEligible .. => .ticketEligible
  | .ticketEntitled .. => .ticketEntitled
  | .ticketCertificate .. => .ticketCertificate
  | .ticketPayment .. => .ticketPayment
  | .ticketAudit .. => .ticketAudit
  | .conventionSunset .. => .conventionSunset
  | .ticketReport .. => .ticketReport
  | .ticketProceeding .. => .ticketProceeding
  | .ticketReview .. => .ticketReview
  | .ticketSanctions .. => .ticketSanctions
  | .nominationTerms .. => .nominationTerms
  | .nominationEligible .. => .nominationEligible
  | .nominationPay .. => .nominationPay
  | .campaignPersonal .. => .campaignPersonal
  | .nominationCertificate .. => .nominationCertificate
  | .nominationAccount .. => .nominationAccount
  | .nominationAudit .. => .nominationAudit
  | .nominationReport .. => .nominationReport
  | .nominationProceedings .. => .nominationProceedings
  | .nominationReview .. => .nominationReview
  | .nominationSanctions .. => .nominationSanctions

theorem electionFunding_every_paragraph (x : ElectionFundingQuestion) :
    coveredRows (electionFundingPlan x) (electionFundingCode x).words ∧
    consequence ⟨electionFundingCode x,some true,.electionFunding x⟩ = .effect (.electionFunding (decidePlan (electionFundingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def roadTransfersLawCode : RoadTransfersLawQuestion → Code
  | .roadTransfers .. => .roadTransfers

theorem roadTransfersLaw_every_paragraph (x : RoadTransfersLawQuestion) :
    coveredRows (roadTransfersLawPlan x) (roadTransfersLawCode x).words ∧
    consequence ⟨roadTransfersLawCode x,some true,.roadTransfersLaw x⟩ = .effect (.roadTransfersLaw (decidePlan (roadTransfersLawPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def transportBudgetsCode : TransportBudgetsQuestion → Code
  | .airportBudget .. => .airportBudget
  | .fishBudget .. => .fishBudget
  | .portBudget .. => .portBudget
  | .inlandWorks .. => .inlandWorks

theorem transportBudgets_every_paragraph (x : TransportBudgetsQuestion) :
    coveredRows (transportBudgetsPlan x) (transportBudgetsCode x).words ∧
    consequence ⟨transportBudgetsCode x,some true,.transportBudgets x⟩ = .effect (.transportBudgets (decidePlan (transportBudgetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cleanupTrustsCode : CleanupTrustsQuestion → Code
  | .superDisbursement .. => .superDisbursement
  | .leakingTankBudget .. => .leakingTankBudget
  | .oilDisbursement .. => .oilDisbursement

theorem cleanupTrusts_every_paragraph (x : CleanupTrustsQuestion) :
    coveredRows (cleanupTrustsPlan x) (cleanupTrustsCode x).words ∧
    consequence ⟨cleanupTrustsCode x,some true,.cleanupTrusts x⟩ = .effect (.cleanupTrusts (decidePlan (cleanupTrustsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def trustAppropriationsCode : TrustAppropriationsQuestion → Code
  | .disabilityTrust .. => .disabilityTrust
  | .injuryTrust .. => .injuryTrust
  | .outcomesTrust .. => .outcomesTrust
  | .investTrust .. => .investTrust

theorem trustAppropriations_every_paragraph (x : TrustAppropriationsQuestion) :
    coveredRows (trustAppropriationsPlan x) (trustAppropriationsCode x).words ∧
    consequence ⟨trustAppropriationsCode x,some true,.trustAppropriations x⟩ = .effect (.trustAppropriations (decidePlan (trustAppropriationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mineBenefitsCode : MineBenefitsQuestion → Code
  | .mineActors .. => .mineActors
  | .combinedTrustees .. => .combinedTrustees
  | .combinedBenefitBudget .. => .combinedBenefitBudget
  | .minePremium .. => .minePremium
  | .mineTransfers .. => .mineTransfers
  | .minerAssignment .. => .minerAssignment
  | .minerPenalty .. => .minerPenalty
  | .employerMinerPlan .. => .employerMinerPlan
  | .alternativeMinerPlan .. => .alternativeMinerPlan
  | .coalClaims .. => .coalClaims

theorem mineBenefits_every_paragraph (x : MineBenefitsQuestion) :
    coveredRows (mineBenefitsPlan x) (mineBenefitsCode x).words ∧
    consequence ⟨mineBenefitsCode x,some true,.mineBenefits x⟩ = .effect (.mineBenefits (decidePlan (mineBenefitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def planClassificationCode : PlanClassificationQuestion → Code
  | .incorporatedMarketReform .. => .incorporatedMarketReform
  | .reimbursementClassification .. => .reimbursementClassification
  | .groupPlanVocabulary .. => .groupPlanVocabulary

theorem planClassification_every_paragraph (x : PlanClassificationQuestion) :
    coveredRows (planClassificationPlan x) (planClassificationCode x).words ∧
    consequence ⟨planClassificationCode x,some true,.planClassification x⟩ = .effect (.planClassification (decidePlan (planClassificationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enrollRightsCode : EnrollRightsQuestion → Code
  | .planEntryPeriods .. => .planEntryPeriods
  | .entryDecisions .. => .entryDecisions
  | .groupRenewal .. => .groupRenewal
  | .deliveryProtection .. => .deliveryProtection
  | .leaveContinuity .. => .leaveContinuity

theorem enrollRights_every_paragraph (x : EnrollRightsQuestion) :
    coveredRows (enrollRightsPlan x) (enrollRightsCode x).words ∧
    consequence ⟨enrollRightsCode x,some true,.enrollRights x⟩ = .effect (.enrollRights (decidePlan (enrollRightsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mentalParityCode : MentalParityQuestion → Code
  | .mentalParityLaw .. => .mentalParityLaw

theorem mentalParity_every_paragraph (x : MentalParityQuestion) :
    coveredRows (mentalParityPlan x) (mentalParityCode x).words ∧
    consequence ⟨mentalParityCode x,some true,.mentalParity x⟩ = .effect (.mentalParity (decidePlan (mentalParityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def billProtectionCode : BillProtectionQuestion → Code
  | .servicePayment .. => .servicePayment
  | .flightPayment .. => .flightPayment

theorem billProtection_every_paragraph (x : BillProtectionQuestion) :
    coveredRows (billProtectionPlan x) (billProtectionCode x).words ∧
    consequence ⟨billProtectionCode x,some true,.billProtection x⟩ = .effect (.billProtection (decidePlan (billProtectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def providerSafeguardsCode : ProviderSafeguardsQuestion → Code
  | .continueCare .. => .continueCare
  | .listingError .. => .listingError
  | .specialistChoice .. => .specialistChoice
  | .airUsageYear .. => .airUsageYear
  | .noGags .. => .noGags

theorem providerSafeguards_every_paragraph (x : ProviderSafeguardsQuestion) :
    coveredRows (providerSafeguardsPlan x) (providerSafeguardsCode x).words ∧
    consequence ⟨providerSafeguardsCode x,some true,.providerSafeguards x⟩ = .effect (.providerSafeguards (decidePlan (providerSafeguardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pharmacyManagementCode : PharmacyManagementQuestion → Code
  | .annualCostSurvey .. => .annualCostSurvey
  | .managerDisclosure .. => .managerDisclosure

theorem pharmacyManagement_every_paragraph (x : PharmacyManagementQuestion) :
    coveredRows (pharmacyManagementPlan x) (pharmacyManagementCode x).words ∧
    consequence ⟨pharmacyManagementCode x,some true,.pharmacyManagement x⟩ = .effect (.pharmacyManagement (decidePlan (pharmacyManagementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def lifeContractsCode : LifeContractsQuestion → Code
  | .statutoryLife .. => .statutoryLife
  | .endowmentTest .. => .endowmentTest

theorem lifeContracts_every_paragraph (x : LifeContractsQuestion) :
    coveredRows (lifeContractsPlan x) (lifeContractsCode x).words ∧
    consequence ⟨lifeContractsCode x,some true,.lifeContracts x⟩ = .effect (.lifeContracts (decidePlan (lifeContractsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def carePolicyLawCode : CarePolicyLawQuestion → Code
  | .longCareTests .. => .longCareTests

theorem carePolicyLaw_every_paragraph (x : CarePolicyLawQuestion) :
    coveredRows (carePolicyLawPlan x) (carePolicyLawCode x).words ∧
    consequence ⟨carePolicyLawCode x,some true,.carePolicyLaw x⟩ = .effect (.carePolicyLaw (decidePlan (carePolicyLawPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicAndPayrollCode : PublicAndPayrollQuestion → Code
  | .publicIncomeRevenue .. => .publicIncomeRevenue
  | .organizationContract .. => .organizationContract

theorem publicAndPayroll_every_paragraph (x : PublicAndPayrollQuestion) :
    coveredRows (publicAndPayrollPlan x) (publicAndPayrollCode x).words ∧
    consequence ⟨publicAndPayrollCode x,some true,.publicAndPayroll x⟩ = .effect (.publicAndPayroll (decidePlan (publicAndPayrollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def tribalGovernmentsCode : TribalGovernmentsQuestion → Code
  | .tribalHolding .. => .tribalHolding
  | .tribalFishing .. => .tribalFishing

theorem tribalGovernments_every_paragraph (x : TribalGovernmentsQuestion) :
    coveredRows (tribalGovernmentsPlan x) (tribalGovernmentsCode x).words ∧
    consequence ⟨tribalGovernmentsCode x,some true,.tribalGovernments x⟩ = .effect (.tribalGovernments (decidePlan (tribalGovernmentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def concessionsLawCode : ConcessionsLawQuestion → Code
  | .concessionLoan .. => .concessionLoan

theorem concessionsLaw_every_paragraph (x : ConcessionsLawQuestion) :
    coveredRows (concessionsLawPlan x) (concessionsLawCode x).words ∧
    consequence ⟨concessionsLawCode x,some true,.concessionsLaw x⟩ = .effect (.concessionsLaw (decidePlan (concessionsLawPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def inversionLawCode : InversionLawQuestion → Code
  | .inversionGainFloor .. => .inversionGainFloor

theorem inversionLaw_every_paragraph (x : InversionLawQuestion) :
    coveredRows (inversionLawPlan x) (inversionLawCode x).words ∧
    consequence ⟨inversionLawCode x,some true,.inversionLaw x⟩ = .effect (.inversionLaw (decidePlan (inversionLawPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def administrativeAuthorityCode : AdministrativeAuthorityQuestion → Code
  | .administerCode .. => .administerCode
  | .staffDirection .. => .staffDirection
  | .regulationDates .. => .regulationDates
  | .editorialAid .. => .editorialAid
  | .dailyDeposits .. => .dailyDeposits
  | .hardshipOrder .. => .hardshipOrder
  | .payWindow .. => .payWindow
  | .transitionDates .. => .transitionDates

theorem administrativeAuthority_every_paragraph (x : AdministrativeAuthorityQuestion) :
    coveredRows (administrativeAuthorityPlan x) (administrativeAuthorityCode x).words ∧
    consequence ⟨administrativeAuthorityCode x,some true,.administrativeAuthority x⟩ = .effect (.administrativeAuthority (decidePlan (administrativeAuthorityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyDutiesCode : AgencyDutiesQuestion → Code
  | .oversightVote .. => .oversightVote
  | .commissionerDuties .. => .commissionerDuties

theorem agencyDuties_every_paragraph (x : AgencyDutiesQuestion) :
    coveredRows (agencyDutiesPlan x) (agencyDutiesCode x).words ∧
    consequence ⟨agencyDutiesCode x,some true,.agencyDuties x⟩ = .effect (.agencyDuties (decidePlan (agencyDutiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxTermsLawCode : DefinitionsInquiry → Code
  | .defineTerms .. => .defineTerms

theorem taxTermsLaw_every_paragraph (x : DefinitionsInquiry) :
    coveredRows (taxTermsLawPlan x) (taxTermsLawCode x).words ∧
    consequence ⟨taxTermsLawCode x,some true,.taxTermsLaw x⟩ = .effect (.taxTermsLaw (decidePlan (taxTermsLawPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def payerDocumentsCode : PayerDocumentsQuestion → Code
  | .businessPayee .. => .businessPayee
  | .directService .. => .directService
  | .networkSales .. => .networkSales
  | .vehicleBorrower .. => .vehicleBorrower

theorem payerDocuments_every_paragraph (x : PayerDocumentsQuestion) :
    coveredRows (payerDocumentsPlan x) (payerDocumentsCode x).words ∧
    consequence ⟨payerDocumentsCode x,some true,.payerDocuments x⟩ = .effect (.payerDocuments (decidePlan (payerDocumentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def yieldDocumentsCode : YieldDocumentsQuestion → Code
  | .dividendReports .. => .dividendReports
  | .interestReports .. => .interestReports
  | .royaltyReports .. => .royaltyReports
  | .mortgageReports .. => .mortgageReports
  | .dischargeReport .. => .dischargeReport

theorem yieldDocuments_every_paragraph (x : YieldDocumentsQuestion) :
    coveredRows (yieldDocumentsPlan x) (yieldDocumentsCode x).words ∧
    consequence ⟨yieldDocumentsCode x,some true,.yieldDocuments x⟩ = .effect (.yieldDocuments (decidePlan (yieldDocumentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .islandEarnedCredit => interpretationOf library territorialCreditsCode territorialCreditsPlan
      .territorialCredits .territorialCredits territorialCredits_every_paragraph (.islandEarnedCredit puertoReimbursement)
  | .advance2021 => interpretationOf library territorialCreditsCode territorialCreditsPlan
      .territorialCredits .territorialCredits territorialCredits_every_paragraph (.advance2021 mainlandSummer)
  | .revenueExamination => interpretationOf library summonsTimingCode summonsTimingPlan
      .summonsTiming .summonsTiming summonsTiming_every_paragraph (.revenueExamination (bankRecipient 24))
  | .noticeService => interpretationOf library summonsTimingCode summonsTimingPlan
      .summonsTiming .summonsTiming summonsTiming_every_paragraph (.noticeService (bankRecipient 24))
  | .enforceDocument => interpretationOf library summonsTimingCode summonsTimingPlan
      .summonsTiming .summonsTiming summonsTiming_every_paragraph (.enforceDocument (bankRecipient 24))
  | .examinationHour => interpretationOf library summonsTimingCode summonsTimingPlan
      .summonsTiming .summonsTiming summonsTiming_every_paragraph (.examinationHour (bankRecipient 24))
  | .soughtRecords => interpretationOf library summonsTimingCode summonsTimingPlan
      .summonsTiming .summonsTiming summonsTiming_every_paragraph (.soughtRecords (bankRecipient 24))
  | .witnessCostsIRS => interpretationOf library summonsTimingCode summonsTimingPlan
      .summonsTiming .summonsTiming summonsTiming_every_paragraph (.witnessCostsIRS (bankRecipient 24))
  | .districtSurvey => interpretationOf library agencyRemediesCode agencyRemediesPlan
      .agencyRemedies .agencyRemedies agencyRemedies_every_paragraph (.districtSurvey true)
  | .taxedPremises => interpretationOf library agencyRemediesCode agencyRemediesPlan
      .agencyRemedies .agencyRemedies agencyRemedies_every_paragraph (.taxedPremises ⟨true,true,false⟩)
  | .officialFinancialAudit => interpretationOf library agencyRemediesCode agencyRemediesPlan
      .agencyRemedies .agencyRemedies agencyRemedies_every_paragraph (.officialFinancialAudit (⟨.specialCriminal,true,true,true,true,true,60000,49000,300,220,⟨2024,1,1⟩,some ⟨2025,3,15⟩,some ⟨2024,12,31⟩⟩))
  | .examinationLinks => interpretationOf library agencyRemediesCode agencyRemediesPlan
      .agencyRemedies .agencyRemedies agencyRemedies_every_paragraph (.examinationLinks 0)
  | .revenueDistrict => interpretationOf library agencyRemediesCode agencyRemediesPlan
      .agencyRemedies .agencyRemedies agencyRemedies_every_paragraph (.revenueDistrict ⟨2,false,false⟩)
  | .treasuryCertification => interpretationOf library agencyRemediesCode agencyRemediesPlan
      .agencyRemedies .agencyRemedies agencyRemedies_every_paragraph (.treasuryCertification ⟨false,true⟩)
  | .whistleblowerRemedy => interpretationOf library agencyRemediesCode agencyRemediesPlan
      .agencyRemedies .agencyRemedies agencyRemedies_every_paragraph (.whistleblowerRemedy incomeDisputeAward)
  | .stateAgencyExpense => interpretationOf library agencyRemediesCode agencyRemediesPlan
      .agencyRemedies .agencyRemedies agencyRemedies_every_paragraph (.stateAgencyExpense ⟨true,false,6500,48000⟩)
  | .churchLimit => interpretationOf library protectedReviewsCode protectedReviewsPlan
      .protectedReviews .protectedReviews protectedReviews_every_paragraph (.churchLimit (churchSample 16))
  | .softwareDuties => interpretationOf library protectedReviewsCode protectedReviewsPlan
      .protectedReviews .protectedReviews protectedReviews_every_paragraph (.softwareDuties softwareSample)
  | .islandAssessment => interpretationOf library islandAccountsCode islandAccountsPlan
      .islandAccounts .islandAccounts islandAccounts_every_paragraph (.islandAssessment ⟨.guam,false,true⟩)
  | .rumRemittance => interpretationOf library islandAccountsCode islandAccountsPlan
      .islandAccounts .islandAccounts islandAccounts_every_paragraph (.rumRemittance rumEntrySample)
  | .islandDestination => interpretationOf library islandAccountsCode islandAccountsPlan
      .islandAccounts .islandAccounts islandAccounts_every_paragraph (.islandDestination ⟨.virginIslands,true,true,8512,10122⟩)
  | .islandIncomeAccount => interpretationOf library islandAccountsCode islandAccountsPlan
      .islandAccounts .islandAccounts islandAccounts_every_paragraph (.islandIncomeAccount ⟨.samoa,true,10800,1300,900,0,0⟩)
  | .islandReference => interpretationOf library islandAccountsCode islandAccountsPlan
      .islandAccounts .islandAccounts islandAccounts_every_paragraph (.islandReference 0)
  | .selectCommittee => interpretationOf library committeeInquiryCode committeeInquiryPlan
      .committeeInquiry .committeeInquiry committeeInquiry_every_paragraph (.selectCommittee (committeeExample 15))
  | .committeeProceedings => interpretationOf library committeeInquiryCode committeeInquiryPlan
      .committeeInquiry .committeeInquiry committeeInquiry_every_paragraph (.committeeProceedings (committeeExample 15))
  | .committeeDuties => interpretationOf library committeeInquiryCode committeeInquiryPlan
      .committeeInquiry .committeeInquiry committeeInquiry_every_paragraph (.committeeDuties (committeeExample 15))
  | .directCommitteeData => interpretationOf library committeeInquiryCode committeeInquiryPlan
      .committeeInquiry .committeeInquiry committeeInquiry_every_paragraph (.directCommitteeData (committeeExample 15))
  | .ticketTerms => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketTerms minorTicket)
  | .ticketEligible => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketEligible minorTicket)
  | .ticketEntitled => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketEntitled minorTicket)
  | .ticketCertificate => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketCertificate minorTicket)
  | .ticketPayment => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketPayment minorTicket)
  | .ticketAudit => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketAudit minorTicket)
  | .conventionSunset => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.conventionSunset minorTicket)
  | .ticketReport => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketReport minorTicket)
  | .ticketProceeding => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketProceeding minorTicket)
  | .ticketReview => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketReview minorTicket)
  | .ticketSanctions => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.ticketSanctions minorTicket)
  | .nominationTerms => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationTerms nominatedTicket)
  | .nominationEligible => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationEligible nominatedTicket)
  | .nominationPay => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationPay nominatedTicket)
  | .campaignPersonal => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.campaignPersonal nominatedTicket)
  | .nominationCertificate => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationCertificate nominatedTicket)
  | .nominationAccount => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationAccount nominatedTicket)
  | .nominationAudit => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationAudit nominatedTicket)
  | .nominationReport => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationReport nominatedTicket)
  | .nominationProceedings => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationProceedings nominatedTicket)
  | .nominationReview => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationReview nominatedTicket)
  | .nominationSanctions => interpretationOf library electionFundingCode electionFundingPlan
      .electionFunding .electionFunding electionFunding_every_paragraph (.nominationSanctions nominatedTicket)
  | .roadTransfers => interpretationOf library roadTransfersLawCode roadTransfersLawPlan
      .roadTransfersLaw .roadTransfersLaw roadTransfersLaw_every_paragraph (.roadTransfers motorboatAcct)
  | .airportBudget => interpretationOf library transportBudgetsCode transportBudgetsPlan
      .transportBudgets .transportBudgets transportBudgets_every_paragraph (.airportBudget ⟨motorboatAcct,0,0,450,0,0,0,0,50,60,90,40,15,0,false,true,false,none,.traffic⟩)
  | .fishBudget => interpretationOf library transportBudgetsCode transportBudgetsPlan
      .transportBudgets .transportBudgets transportBudgets_every_paragraph (.fishBudget wetlandEngine)
  | .portBudget => interpretationOf library transportBudgetsCode transportBudgetsPlan
      .transportBudgets .transportBudgets transportBudgets_every_paragraph (.portBudget ⟨.administration,4500,7000,130,40000,4999990⟩)
  | .inlandWorks => interpretationOf library transportBudgetsCode transportBudgetsPlan
      .transportBudgets .transportBudgets transportBudgets_every_paragraph (.inlandWorks ⟨20000,32000,6900,9500,true,true⟩)
  | .superDisbursement => interpretationOf library cleanupTrustsCode cleanupTrustsPlan
      .cleanupTrusts .cleanupTrusts cleanupTrusts_every_paragraph (.superDisbursement ⟨fundOilCase,.cerclaM,0,0,0,0,0,0,12000,false,false,false,none⟩)
  | .leakingTankBudget => interpretationOf library cleanupTrustsCode cleanupTrustsPlan
      .cleanupTrusts .cleanupTrusts cleanupTrusts_every_paragraph (.leakingTankBudget ⟨fundOilCase,120,0,90,20,450,true,false,false,none,.none⟩)
  | .oilDisbursement => interpretationOf library cleanupTrustsCode cleanupTrustsPlan
      .cleanupTrusts .cleanupTrusts cleanupTrusts_every_paragraph (.oilDisbursement naturalSpill)
  | .disabilityTrust => interpretationOf library trustAppropriationsCode trustAppropriationsPlan
      .trustAppropriations .trustAppropriations trustAppropriations_every_paragraph (.disabilityTrust ⟨200,5,2,3,0,0,30,31,0,false,true,true,false,true,false,false,false,false,true,false,.defaultBenefit⟩)
  | .injuryTrust => interpretationOf library trustAppropriationsCode trustAppropriationsPlan
      .trustAppropriations .trustAppropriations trustAppropriations_every_paragraph (.injuryTrust ⟨19000000,2500000,920,880,20000,9495000,200,8900,⟨2025,1,12⟩,false,true,true⟩)
  | .outcomesTrust => interpretationOf library trustAppropriationsCode trustAppropriationsPlan
      .trustAppropriations .trustAppropriations trustAppropriations_every_paragraph (.outcomesTrust ⟨2025,2000,210,0,0,false⟩)
  | .investTrust => interpretationOf library trustAppropriationsCode trustAppropriationsPlan
      .trustAppropriations .trustAppropriations trustAppropriations_every_paragraph (.investTrust ⟨20000,300,90,108,234,true,false,false⟩)
  | .mineActors => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.mineActors survivorBill)
  | .combinedTrustees => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.combinedTrustees survivorBill)
  | .combinedBenefitBudget => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.combinedBenefitBudget survivorBill)
  | .minePremium => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.minePremium survivorBill)
  | .mineTransfers => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.mineTransfers survivorBill)
  | .minerAssignment => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.minerAssignment survivorBill)
  | .minerPenalty => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.minerPenalty survivorBill)
  | .employerMinerPlan => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.employerMinerPlan survivorBill)
  | .alternativeMinerPlan => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.alternativeMinerPlan survivorBill)
  | .coalClaims => interpretationOf library mineBenefitsCode mineBenefitsPlan
      .mineBenefits .mineBenefits mineBenefits_every_paragraph (.coalClaims survivorBill)
  | .incorporatedMarketReform => interpretationOf library planClassificationCode planClassificationPlan
      .planClassification .planClassification planClassification_every_paragraph (.incorporatedMarketReform planTermsExample)
  | .reimbursementClassification => interpretationOf library planClassificationCode planClassificationPlan
      .planClassification .planClassification planClassification_every_paragraph (.reimbursementClassification hrAccount)
  | .groupPlanVocabulary => interpretationOf library planClassificationCode planClassificationPlan
      .planClassification .planClassification planClassification_every_paragraph (.groupPlanVocabulary planTermsExample)
  | .planEntryPeriods => interpretationOf library enrollRightsCode enrollRightsPlan
      .enrollRights .enrollRights enrollRights_every_paragraph (.planEntryPeriods newbornEnrollment)
  | .entryDecisions => interpretationOf library enrollRightsCode enrollRightsPlan
      .enrollRights .enrollRights enrollRights_every_paragraph (.entryDecisions oneEmployeeRule)
  | .groupRenewal => interpretationOf library enrollRightsCode enrollRightsPlan
      .enrollRights .enrollRights enrollRights_every_paragraph (.groupRenewal ⟨planTermsExample,⟨true,false,false,false,false,false,false,false⟩⟩)
  | .deliveryProtection => interpretationOf library enrollRightsCode enrollRightsPlan
      .enrollRights .enrollRights enrollRights_every_paragraph (.deliveryProtection (TaxLaw.HealthPlans.consult .federalOnly false false))
  | .leaveContinuity => interpretationOf library enrollRightsCode enrollRightsPlan
      .enrollRights .enrollRights enrollRights_every_paragraph (.leaveContinuity ⟨planTermsExample,⟨2025,6,30⟩,⟨2027,1,1⟩,true,true,true,true,true,true,true,true⟩)
  | .mentalParityLaw => interpretationOf library mentalParityCode mentalParityPlan
      .mentalParity .mentalParity mentalParity_every_paragraph (.mentalParityLaw parityStart)
  | .servicePayment => interpretationOf library billProtectionCode billProtectionPlan
      .billProtection .billProtection billProtection_every_paragraph (.servicePayment hospitalExpense)
  | .flightPayment => interpretationOf library billProtectionCode billProtectionPlan
      .billProtection .billProtection billProtection_every_paragraph (.flightPayment flightExpense)
  | .continueCare => interpretationOf library providerSafeguardsCode providerSafeguardsPlan
      .providerSafeguards .providerSafeguards providerSafeguards_every_paragraph (.continueCare (⟨TaxLaw.HealthPlans.ordinary 4,⟨.inpatientOrInstitutional,true,false,⟨2025,4,10⟩,⟨2025,5,15⟩,true⟩,.contract,false⟩))
  | .listingError => interpretationOf library providerSafeguardsCode providerSafeguardsPlan
      .providerSafeguards .providerSafeguards providerSafeguards_every_paragraph (.listingError missingSite)
  | .specialistChoice => interpretationOf library providerSafeguardsCode providerSafeguardsPlan
      .providerSafeguards .providerSafeguards providerSafeguards_every_paragraph (.specialistChoice (⟨TaxLaw.HealthPlans.ordinary 20,true,true,true,true,false,true,true,true,false⟩))
  | .airUsageYear => interpretationOf library providerSafeguardsCode providerSafeguardsPlan
      .providerSafeguards .providerSafeguards providerSafeguards_every_paragraph (.airUsageYear (⟨TaxLaw.HealthPlans.ordinary 80,none,false⟩))
  | .noGags => interpretationOf library providerSafeguardsCode providerSafeguardsPlan
      .providerSafeguards .providerSafeguards providerSafeguards_every_paragraph (.noGags (⟨TaxLaw.HealthPlans.ordinary 3,⟨true,true,false,true⟩,false⟩))
  | .annualCostSurvey => interpretationOf library pharmacyManagementCode pharmacyManagementPlan
      .pharmacyManagement .pharmacyManagement pharmacyManagement_every_paragraph (.annualCostSurvey spendingReference)
  | .managerDisclosure => interpretationOf library pharmacyManagementCode pharmacyManagementPlan
      .pharmacyManagement .pharmacyManagement pharmacyManagement_every_paragraph (.managerDisclosure (benefitReport 3))
  | .statutoryLife => interpretationOf library lifeContractsCode lifeContractsPlan
      .lifeContracts .lifeContracts lifeContracts_every_paragraph (.statutoryLife nearCorridor)
  | .endowmentTest => interpretationOf library lifeContractsCode lifeContractsPlan
      .lifeContracts .lifeContracts lifeContracts_every_paragraph (.endowmentTest nearCorridor)
  | .longCareTests => interpretationOf library carePolicyLawCode carePolicyLawPlan
      .carePolicyLaw .carePolicyLaw carePolicyLaw_every_paragraph (.longCareTests retirementCoverage)
  | .publicIncomeRevenue => interpretationOf library publicAndPayrollCode publicAndPayrollPlan
      .publicAndPayroll .publicAndPayroll publicAndPayroll_every_paragraph (.publicIncomeRevenue energyStreams)
  | .organizationContract => interpretationOf library publicAndPayrollCode publicAndPayrollPlan
      .publicAndPayroll .publicAndPayroll publicAndPayroll_every_paragraph (.organizationContract peoOffice)
  | .tribalHolding => interpretationOf library tribalGovernmentsCode tribalGovernmentsPlan
      .tribalGovernments .tribalGovernments tribalGovernments_every_paragraph (.tribalHolding tribalEarned)
  | .tribalFishing => interpretationOf library tribalGovernmentsCode tribalGovernmentsPlan
      .tribalGovernments .tribalGovernments tribalGovernments_every_paragraph (.tribalFishing (tribalFishery 1000))
  | .concessionLoan => interpretationOf library concessionsLawCode concessionsLawPlan
      .concessionsLaw .concessionsLaw concessionsLaw_every_paragraph (.concessionLoan familyDemandLoan)
  | .inversionGainFloor => interpretationOf library inversionLawCode inversionLawPlan
      .inversionLaw .inversionLaw inversionLaw_every_paragraph (.inversionGainFloor (crossHolding 70))
  | .administerCode => interpretationOf library administrativeAuthorityCode administrativeAuthorityPlan
      .administrativeAuthority .administrativeAuthority administrativeAuthority_every_paragraph (.administerCode ⟨64,false,false,false⟩)
  | .staffDirection => interpretationOf library administrativeAuthorityCode administrativeAuthorityPlan
      .administrativeAuthority .administrativeAuthority administrativeAuthority_every_paragraph (.staffDirection (⟨false,true,false,true,150,some ⟨2025,2,1⟩⟩))
  | .regulationDates => interpretationOf library administrativeAuthorityCode administrativeAuthorityPlan
      .administrativeAuthority .administrativeAuthority administrativeAuthority_every_paragraph (.regulationDates regDelay)
  | .editorialAid => interpretationOf library administrativeAuthorityCode administrativeAuthorityPlan
      .administrativeAuthority .administrativeAuthority administrativeAuthority_every_paragraph (.editorialAid .seeCrossReference)
  | .dailyDeposits => interpretationOf library administrativeAuthorityCode administrativeAuthorityPlan
      .administrativeAuthority .administrativeAuthority administrativeAuthority_every_paragraph (.dailyDeposits ⟨.stateHelp,800000,50000,none⟩)
  | .hardshipOrder => interpretationOf library administrativeAuthorityCode administrativeAuthorityPlan
      .administrativeAuthority .administrativeAuthority administrativeAuthority_every_paragraph (.hardshipOrder heldRefund)
  | .payWindow => interpretationOf library administrativeAuthorityCode administrativeAuthorityPlan
      .administrativeAuthority .administrativeAuthority administrativeAuthority_every_paragraph (.payWindow ⟨⟨2025,9,30⟩,9503,true⟩)
  | .transitionDates => interpretationOf library administrativeAuthorityCode administrativeAuthorityPlan
      .administrativeAuthority .administrativeAuthority administrativeAuthority_every_paragraph (.transitionDates ⟨1,⟨1954,12,31⟩,⟨1954,1,1⟩,⟨1954,1,1⟩,false,false,false,none⟩)
  | .oversightVote => interpretationOf library agencyDutiesCode agencyDutiesPlan
      .agencyDuties .agencyDuties agencyDuties_every_paragraph (.oversightVote agencyMeeting)
  | .commissionerDuties => interpretationOf library agencyDutiesCode agencyDutiesPlan
      .agencyDuties .agencyDuties agencyDuties_every_paragraph (.commissionerDuties fileDispute)
  | .defineTerms => interpretationOf library taxTermsLawCode taxTermsLawPlan
      .taxTermsLaw .taxTermsLaw taxTermsLaw_every_paragraph (.defineTerms financialDefinitions)
  | .businessPayee => interpretationOf library payerDocumentsCode payerDocumentsPlan
      .payerDocuments .payerDocuments payerDocuments_every_paragraph (.businessPayee ({reason := .other,dollars := 600}))
  | .directService => interpretationOf library payerDocumentsCode payerDocumentsPlan
      .payerDocuments .payerDocuments payerDocuments_every_paragraph (.directService ({reason := .services,dollars := 2000,year := 2026}))
  | .networkSales => interpretationOf library payerDocumentsCode payerDocumentsPlan
      .payerDocuments .payerDocuments payerDocuments_every_paragraph (.networkSales networkService)
  | .vehicleBorrower => interpretationOf library payerDocumentsCode payerDocumentsPlan
      .payerDocuments .payerDocuments payerDocuments_every_paragraph (.vehicleBorrower reportedVehicle)
  | .dividendReports => interpretationOf library yieldDocumentsCode yieldDocumentsPlan
      .yieldDocuments .yieldDocuments yieldDocuments_every_paragraph (.dividendReports ({gross := 200,dividendPortion := some 15}))
  | .interestReports => interpretationOf library yieldDocumentsCode yieldDocumentsPlan
      .yieldDocuments .yieldDocuments yieldDocuments_every_paragraph (.interestReports tenRemic)
  | .royaltyReports => interpretationOf library yieldDocumentsCode yieldDocumentsPlan
      .yieldDocuments .yieldDocuments yieldDocuments_every_paragraph (.royaltyReports ({gross := 10,nominee := true}))
  | .mortgageReports => interpretationOf library yieldDocumentsCode yieldDocumentsPlan
      .yieldDocuments .yieldDocuments yieldDocuments_every_paragraph (.mortgageReports sixHundredMortgage)
  | .dischargeReport => interpretationOf library yieldDocumentsCode yieldDocumentsPlan
      .yieldDocuments .yieldDocuments yieldDocuments_every_paragraph (.dischargeReport ⟨.regulated,⟨2025,6,1⟩,600,false,true,[]⟩)

def catalog : List Code := [
  .islandEarnedCredit, .advance2021, .revenueExamination, .noticeService, .enforceDocument,
  .examinationHour, .soughtRecords, .witnessCostsIRS, .districtSurvey, .taxedPremises,
  .officialFinancialAudit, .examinationLinks, .revenueDistrict, .treasuryCertification, .whistleblowerRemedy,
  .stateAgencyExpense, .churchLimit, .softwareDuties, .islandAssessment, .rumRemittance,
  .islandDestination, .islandIncomeAccount, .islandReference, .selectCommittee, .committeeProceedings,
  .committeeDuties, .directCommitteeData, .ticketTerms, .ticketEligible, .ticketEntitled,
  .ticketCertificate, .ticketPayment, .ticketAudit, .conventionSunset, .ticketReport,
  .ticketProceeding, .ticketReview, .ticketSanctions, .nominationTerms, .nominationEligible,
  .nominationPay, .campaignPersonal, .nominationCertificate, .nominationAccount, .nominationAudit,
  .nominationReport, .nominationProceedings, .nominationReview, .nominationSanctions, .roadTransfers,
  .airportBudget, .fishBudget, .portBudget, .inlandWorks, .superDisbursement,
  .leakingTankBudget, .oilDisbursement, .disabilityTrust, .injuryTrust, .outcomesTrust,
  .investTrust, .mineActors, .combinedTrustees, .combinedBenefitBudget, .minePremium,
  .mineTransfers, .minerAssignment, .minerPenalty, .employerMinerPlan, .alternativeMinerPlan,
  .coalClaims, .incorporatedMarketReform, .reimbursementClassification, .groupPlanVocabulary, .planEntryPeriods,
  .entryDecisions, .groupRenewal, .deliveryProtection, .leaveContinuity, .mentalParityLaw,
  .servicePayment, .flightPayment, .continueCare, .listingError, .specialistChoice,
  .airUsageYear, .noGags, .annualCostSurvey, .managerDisclosure, .statutoryLife,
  .endowmentTest, .longCareTests, .publicIncomeRevenue, .organizationContract, .tribalHolding,
  .tribalFishing, .concessionLoan, .inversionGainFloor, .administerCode, .staffDirection,
  .regulationDates, .editorialAid, .dailyDeposits, .hardshipOrder, .payWindow,
  .transitionDates, .oversightVote, .commissionerDuties, .defineTerms, .businessPayee,
  .directService, .networkSales, .vehicleBorrower, .dividendReports, .interestReports,
  .royaltyReports, .mortgageReports, .dischargeReport]
end TaxLaw.BusinessCreditsTerritorialCreditsLaw

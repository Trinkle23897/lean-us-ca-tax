import TaxLaw.AnnuityAndAccountEventsLetters
import TaxLaw.AreaHiringAndRetention
import TaxLaw.CaliforniaCompetesAgreements
import TaxLaw.CaliforniaHistoricCreditYears
import TaxLaw.CollectiveLedgerTargetsLetters
import TaxLaw.ComparableIncentivesAtState
import TaxLaw.CompensationForBothReturns
import TaxLaw.CorporateEarningsNonprofitUseAndRecognitionTexts
import TaxLaw.CorporateYearWithConsent
import TaxLaw.CreditsFromEmploymentAndDonation
import TaxLaw.DomesticRecipientReturns
import TaxLaw.EarmarkingPensionCashLetters
import TaxLaw.EligibilityAndDeferralLetters
import TaxLaw.EmployeeHealthFundingLetters
import TaxLaw.EndangeredPensionProgramLetters
import TaxLaw.ExpenseOfContributionsLetters
import TaxLaw.FacilitiesAndLeaseChanges
import TaxLaw.FilmingInRebuiltStudios
import TaxLaw.ForeignIncomeBothReturns
import TaxLaw.HybridPaymentAccounts
import TaxLaw.IndexedPensionAmountsLetters
import TaxLaw.IndividualFundingDutyLetters
import TaxLaw.IndividualPensionsAndRolloversLetters
import TaxLaw.InsurerOnBothBooks
import TaxLaw.KeyAndSurvivorCoverageLetters
import TaxLaw.LaboratoryCreditInCalifornia
import TaxLaw.LiquidationYearAccounts
import TaxLaw.OriginalAndSecondFilmRound
import TaxLaw.PensionsAcrossBordersLetters
import TaxLaw.PostGrantRightsLetters
import TaxLaw.ProtectedPensionTermsLetters
import TaxLaw.RecognizedCaliforniaCompanies
import TaxLaw.RegisteredCharitiesInState
import TaxLaw.RelatedPurchaseReturns
import TaxLaw.ScreenMoneyAndReimbursement
import TaxLaw.SharedFundingDutiesLetters
import TaxLaw.StateEventsOnTwoReturns
import TaxLaw.StateIncomeHousingEditions
import TaxLaw.TargetWithDeemedSale
import TaxLaw.UnderfundedPlanRestrictionsLetters
import TaxLaw.UnrelatedEntityAndFoundationRules
import TaxLaw.WhenPensionsOpenLetters
import TaxLaw.WorkerSharesAndDistributionsLetters
import TaxLaw.YearOfCompanyPayments
import TaxLaw.YearOfStapledReturns
namespace TaxLaw.CorporateEarningsNonprofitUseAndRecognitionLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | nonprofitUseAndRecognition (facts : RegisteredNonprofit)
  | charteredExemptUses (facts : OrganizationIncomeEvent)
  | localCreditCertificates (facts : ClaimOnStateTax)
  | stateEmploymentAndTransfer (facts : EmploymentCreditEvent)
  | twoRestorationRounds (facts : RestorationTaxYears)
  | stateCompetesMilestones (facts : JointJobsBids)
  | stateLabElection (facts : LabCreditYear)
  | areaEmploymentLimit (facts : NewEmploymentRequest)
  | basisAndHousingSales (facts : AffordableHousingAward)
  | designatedStudioClaims (facts : DesignatedFilmStage)
  | historicalFilmAwards (facts : ClosedFilmRounds)
  | ordinaryAndStageCredit (facts : SoundstageOrSeries)
  | fourthFilmProgram (facts : FourthYearProduction)
  | stateSpecialBodies (facts : ExemptionOrStanding)
  | statutoryEmployeeStock (facts : PostGrantRightsQuery)
  | nonlocalPensionEmployees (facts : PensionsAcrossBordersQuery)
  | deferralTaxYear (facts : EligibilityAndDeferralQuery)
  | welfareFundingCosts (facts : EmployeeHealthFundingQuery)
  | pensionFundsForMedical (facts : EarmarkingPensionCashQuery)
  | enrollingWorkers (facts : WhenPensionsOpenQuery)
  | survivingParticipant (facts : KeyAndSurvivorCoverageQuery)
  | vestingOfFundedBenefit (facts : ProtectedPensionTermsQuery)
  | employerPensionResponsibility (facts : SharedFundingDutiesQuery)
  | maximumCombinedBenefits (facts : IndexedPensionAmountsQuery)
  | insufficientPensionAssets (facts : UnderfundedPlanRestrictionsQuery)
  | fundingOfCollectivePensions (facts : CollectiveLedgerTargetsQuery)
  | targetOfSingleSponsor (facts : IndividualFundingDutyQuery)
  | progressInBargainedRecovery (facts : EndangeredPensionProgramQuery)
  | participantStockSafeguards (facts : WorkerSharesAndDistributionsQuery)
  | sponsorsEmployeePlans (facts : ExpenseOfContributionsQuery)
  | annualTaxOnContracts (facts : AnnuityAndAccountEventsQuery)
  | individualPensionsAndRollovers (facts : IndividualPensionsAndRolloversQuery)
  | recognizedShops (facts : CharityShops)
  | stockPlanDeductions (facts : DeductionYear)
  | bothReceiptLaws (facts : PairedReceipt)
  | conversionYear (facts : ConvertAndDraw)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | nonprofitUseAndRecognition (v : Judgments Effect)
  | charteredExemptUses (v : Judgments Effect)
  | localCreditCertificates (v : Judgments Effect)
  | stateEmploymentAndTransfer (v : Judgments Effect)
  | twoRestorationRounds (v : Judgments Effect)
  | stateCompetesMilestones (v : Judgments Effect)
  | stateLabElection (v : Judgments Effect)
  | areaEmploymentLimit (v : Judgments Effect)
  | basisAndHousingSales (v : Judgments Effect)
  | designatedStudioClaims (v : Judgments Effect)
  | historicalFilmAwards (v : Judgments Effect)
  | ordinaryAndStageCredit (v : Judgments Effect)
  | fourthFilmProgram (v : Judgments Effect)
  | stateSpecialBodies (v : Judgments Effect)
  | statutoryEmployeeStock (v : Judgments Effect)
  | nonlocalPensionEmployees (v : Judgments Effect)
  | deferralTaxYear (v : Judgments Effect)
  | welfareFundingCosts (v : Judgments Effect)
  | pensionFundsForMedical (v : Judgments Effect)
  | enrollingWorkers (v : Judgments Effect)
  | survivingParticipant (v : Judgments Effect)
  | vestingOfFundedBenefit (v : Judgments Effect)
  | employerPensionResponsibility (v : Judgments Effect)
  | maximumCombinedBenefits (v : Judgments Effect)
  | insufficientPensionAssets (v : Judgments Effect)
  | fundingOfCollectivePensions (v : Judgments Effect)
  | targetOfSingleSponsor (v : Judgments Effect)
  | progressInBargainedRecovery (v : Judgments Effect)
  | participantStockSafeguards (v : Judgments Effect)
  | sponsorsEmployeePlans (v : Judgments Effect)
  | annualTaxOnContracts (v : Judgments Effect)
  | individualPensionsAndRollovers (v : Judgments Effect)
  | recognizedShops (v : BothCharityTaxes)
  | stockPlanDeductions (v : EmployeeStockDeductions)
  | bothReceiptLaws (v : PaymentOnBothReturns)
  | conversionYear (v : ResultsOfConversion)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .nonprofitUseAndRecognition x => ByText.fromRule .nonprofitUseAndRecognition
      (ReturnsAndCollectionLaw.resolve (nonprofitUseAndRecognitionRule c.label) x) _ (nonprofitUseAndRecognition_cases c.label x)
  | .charteredExemptUses x => ByText.fromRule .charteredExemptUses
      (ReturnsAndCollectionLaw.resolve (charteredExemptUsesRule c.label) x) _ (charteredExemptUses_cases c.label x)
  | .localCreditCertificates x => ByText.fromRule .localCreditCertificates
      (ReturnsAndCollectionLaw.resolve (localCreditCertificatesRule c.label) x) _ (localCreditCertificates_cases c.label x)
  | .stateEmploymentAndTransfer x => ByText.fromRule .stateEmploymentAndTransfer
      (ReturnsAndCollectionLaw.resolve (stateEmploymentAndTransferRule c.label) x) _ (stateEmploymentAndTransfer_cases c.label x)
  | .twoRestorationRounds x => ByText.fromRule .twoRestorationRounds
      (ReturnsAndCollectionLaw.resolve (twoRestorationRoundsRule c.label) x) _ (twoRestorationRounds_cases c.label x)
  | .stateCompetesMilestones x => ByText.fromRule .stateCompetesMilestones
      (ReturnsAndCollectionLaw.resolve (stateCompetesMilestonesRule c.label) x) _ (stateCompetesMilestones_cases c.label x)
  | .stateLabElection x => ByText.fromRule .stateLabElection
      (ReturnsAndCollectionLaw.resolve (stateLabElectionRule c.label) x) _ (stateLabElection_cases c.label x)
  | .areaEmploymentLimit x => ByText.fromRule .areaEmploymentLimit
      (ReturnsAndCollectionLaw.resolve (areaEmploymentLimitRule c.label) x) _ (areaEmploymentLimit_cases c.label x)
  | .basisAndHousingSales x => ByText.fromRule .basisAndHousingSales
      (ReturnsAndCollectionLaw.resolve (basisAndHousingSalesRule c.label) x) _ (basisAndHousingSales_cases c.label x)
  | .designatedStudioClaims x => ByText.fromRule .designatedStudioClaims
      (ReturnsAndCollectionLaw.resolve (designatedStudioClaimsRule c.label) x) _ (designatedStudioClaims_cases c.label x)
  | .historicalFilmAwards x => ByText.fromRule .historicalFilmAwards
      (ReturnsAndCollectionLaw.resolve (historicalFilmAwardsRule c.label) x) _ (historicalFilmAwards_cases c.label x)
  | .ordinaryAndStageCredit x => ByText.fromRule .ordinaryAndStageCredit
      (ReturnsAndCollectionLaw.resolve (ordinaryAndStageCreditRule c.label) x) _ (ordinaryAndStageCredit_cases c.label x)
  | .fourthFilmProgram x => ByText.fromRule .fourthFilmProgram
      (ReturnsAndCollectionLaw.resolve (fourthFilmProgramRule c.label) x) _ (fourthFilmProgram_cases c.label x)
  | .stateSpecialBodies x => ByText.fromRule .stateSpecialBodies
      (ReturnsAndCollectionLaw.resolve (stateSpecialBodiesRule c.label) x) _ (stateSpecialBodies_cases c.label x)
  | .statutoryEmployeeStock x => ByText.fromRule .statutoryEmployeeStock
      (ReturnsAndCollectionLaw.resolve (statutoryEmployeeStockRule c.label) x) _ (statutoryEmployeeStock_cases c.label x)
  | .nonlocalPensionEmployees x => ByText.fromRule .nonlocalPensionEmployees
      (ReturnsAndCollectionLaw.resolve (nonlocalPensionEmployeesRule c.label) x) _ (nonlocalPensionEmployees_cases c.label x)
  | .deferralTaxYear x => ByText.fromRule .deferralTaxYear
      (ReturnsAndCollectionLaw.resolve (deferralTaxYearRule c.label) x) _ (deferralTaxYear_cases c.label x)
  | .welfareFundingCosts x => ByText.fromRule .welfareFundingCosts
      (ReturnsAndCollectionLaw.resolve (welfareFundingCostsRule c.label) x) _ (welfareFundingCosts_cases c.label x)
  | .pensionFundsForMedical x => ByText.fromRule .pensionFundsForMedical
      (ReturnsAndCollectionLaw.resolve (pensionFundsForMedicalRule c.label) x) _ (pensionFundsForMedical_cases c.label x)
  | .enrollingWorkers x => ByText.fromRule .enrollingWorkers
      (ReturnsAndCollectionLaw.resolve (enrollingWorkersRule c.label) x) _ (enrollingWorkers_cases c.label x)
  | .survivingParticipant x => ByText.fromRule .survivingParticipant
      (ReturnsAndCollectionLaw.resolve (survivingParticipantRule c.label) x) _ (survivingParticipant_cases c.label x)
  | .vestingOfFundedBenefit x => ByText.fromRule .vestingOfFundedBenefit
      (ReturnsAndCollectionLaw.resolve (vestingOfFundedBenefitRule c.label) x) _ (vestingOfFundedBenefit_cases c.label x)
  | .employerPensionResponsibility x => ByText.fromRule .employerPensionResponsibility
      (ReturnsAndCollectionLaw.resolve (employerPensionResponsibilityRule c.label) x) _ (employerPensionResponsibility_cases c.label x)
  | .maximumCombinedBenefits x => ByText.fromRule .maximumCombinedBenefits
      (ReturnsAndCollectionLaw.resolve (maximumCombinedBenefitsRule c.label) x) _ (maximumCombinedBenefits_cases c.label x)
  | .insufficientPensionAssets x => ByText.fromRule .insufficientPensionAssets
      (ReturnsAndCollectionLaw.resolve (insufficientPensionAssetsRule c.label) x) _ (insufficientPensionAssets_cases c.label x)
  | .fundingOfCollectivePensions x => ByText.fromRule .fundingOfCollectivePensions
      (ReturnsAndCollectionLaw.resolve (fundingOfCollectivePensionsRule c.label) x) _ (fundingOfCollectivePensions_cases c.label x)
  | .targetOfSingleSponsor x => ByText.fromRule .targetOfSingleSponsor
      (ReturnsAndCollectionLaw.resolve (targetOfSingleSponsorRule c.label) x) _ (targetOfSingleSponsor_cases c.label x)
  | .progressInBargainedRecovery x => ByText.fromRule .progressInBargainedRecovery
      (ReturnsAndCollectionLaw.resolve (progressInBargainedRecoveryRule c.label) x) _ (progressInBargainedRecovery_cases c.label x)
  | .participantStockSafeguards x => ByText.fromRule .participantStockSafeguards
      (ReturnsAndCollectionLaw.resolve (participantStockSafeguardsRule c.label) x) _ (participantStockSafeguards_cases c.label x)
  | .sponsorsEmployeePlans x => ByText.fromRule .sponsorsEmployeePlans
      (ReturnsAndCollectionLaw.resolve (sponsorsEmployeePlansRule c.label) x) _ (sponsorsEmployeePlans_cases c.label x)
  | .annualTaxOnContracts x => ByText.fromRule .annualTaxOnContracts
      (ReturnsAndCollectionLaw.resolve (annualTaxOnContractsRule c.label) x) _ (annualTaxOnContracts_cases c.label x)
  | .individualPensionsAndRollovers x => ByText.fromRule .individualPensionsAndRollovers
      (ReturnsAndCollectionLaw.resolve (individualPensionsAndRolloversRule c.label) x) _ (individualPensionsAndRollovers_cases c.label x)
  | .recognizedShops x => ByText.fromRule .recognizedShops
      (ReturnsAndCollectionLaw.resolve (recognizedShopsRule c.label) x) _ (recognizedShops_cases c.label x)
  | .stockPlanDeductions x => ByText.fromRule .stockPlanDeductions
      (ReturnsAndCollectionLaw.resolve (stockPlanDeductionsRule c.label) x) _ (stockPlanDeductions_cases c.label x)
  | .bothReceiptLaws x => ByText.fromRule .bothReceiptLaws
      (ReturnsAndCollectionLaw.resolve (bothReceiptLaws c.label) x) _ (bothReceiptLaws_cases c.label x)
  | .conversionYear x => ByText.fromRule .conversionYear
      (ReturnsAndCollectionLaw.resolve (conversionYearRule c.label) x) _ (conversionYear_cases c.label x)

def library : ByText.Group Code Question Reply := ⟨Code.words,findRule⟩
abbrev Given := ByText.Input Code Question
abbrev Enrolled := library.Entry
abbrev program := library.program
abbrev consequence := library.apply
abbrev Disposition := SourceReading.Decision Reply

theorem on_text {p : Paragraphs.Page} (c : Enrolled p) (g : Option Bool) (q : Question) (v : Reply) :
    consequence ⟨c.rule,g,q⟩ = .effect v ↔
      g = some true ∧ p.body.map Prod.snd = c.rule.words ∧ (findRule c.rule q).permits v :=
  ByText.full_reading library c g q v
end TaxLaw.CorporateEarningsNonprofitUseAndRecognitionLaw

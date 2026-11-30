import TaxLaw.AgencyAuditAndAwards
import TaxLaw.BelowMarketTransfers
import TaxLaw.BusinessCreditsTerritorialCreditsTexts
import TaxLaw.CampaignFinancingCycles
import TaxLaw.CarePolicyProceeds
import TaxLaw.CleanupTrustBudgets
import TaxLaw.CommitteePowersAndVacancies
import TaxLaw.GroupEnrollmentRights
import TaxLaw.HealthParityLimits
import TaxLaw.InversionAndFloor
import TaxLaw.InvestmentStatements
import TaxLaw.IslandRevenueAccounts
import TaxLaw.LifeContractBoundaries
import TaxLaw.MinerHealthAccounts
import TaxLaw.NavigationTrustBudgets
import TaxLaw.OversightAndDisputeCalendar
import TaxLaw.PharmacyDisclosureDates
import TaxLaw.PossessionFamilyCredits
import TaxLaw.ProcessForTaxEvidence
import TaxLaw.ProtectedExaminations
import TaxLaw.ProviderNetworkDuties
import TaxLaw.PublicEntitiesAndAgencies
import TaxLaw.PublicHealthAppropriations
import TaxLaw.RegulationsAndAuthority
import TaxLaw.SurpriseBillAdjudication
import TaxLaw.TitleDefinitionsApplied
namespace TaxLaw.BusinessCreditsTerritorialCreditsLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | territorialCredits (facts : TerritorialCreditsQuestion)
  | summonsTiming (facts : SummonsTimingQuestion)
  | agencyRemedies (facts : AgencyRemediesQuestion)
  | protectedReviews (facts : ProtectedReviewsQuestion)
  | islandAccounts (facts : IslandAccountsQuestion)
  | committeeInquiry (facts : CommitteeInquiryQuestion)
  | electionFunding (facts : ElectionFundingQuestion)
  | roadTransfersLaw (facts : RoadTransfersLawQuestion)
  | transportBudgets (facts : TransportBudgetsQuestion)
  | cleanupTrusts (facts : CleanupTrustsQuestion)
  | trustAppropriations (facts : TrustAppropriationsQuestion)
  | mineBenefits (facts : MineBenefitsQuestion)
  | planClassification (facts : PlanClassificationQuestion)
  | enrollRights (facts : EnrollRightsQuestion)
  | mentalParity (facts : MentalParityQuestion)
  | billProtection (facts : BillProtectionQuestion)
  | providerSafeguards (facts : ProviderSafeguardsQuestion)
  | pharmacyManagement (facts : PharmacyManagementQuestion)
  | lifeContracts (facts : LifeContractsQuestion)
  | carePolicyLaw (facts : CarePolicyLawQuestion)
  | publicAndPayroll (facts : PublicAndPayrollQuestion)
  | tribalGovernments (facts : TribalGovernmentsQuestion)
  | concessionsLaw (facts : ConcessionsLawQuestion)
  | inversionLaw (facts : InversionLawQuestion)
  | administrativeAuthority (facts : AdministrativeAuthorityQuestion)
  | agencyDuties (facts : AgencyDutiesQuestion)
  | taxTermsLaw (facts : DefinitionsInquiry)
  | payerDocuments (facts : PayerDocumentsQuestion)
  | yieldDocuments (facts : YieldDocumentsQuestion)
  | territorialCreditsCalc (facts : CreditsPossession)
  | summonsTimingCalc (facts : SummonsCase)
  | agencyRemediesCalc (facts : AgencyRemediesQuestion)
  | protectedReviewsCalc (facts : ProtectedReviewsQuestion)
  | islandAccountsCalc (facts : IslandAccountsQuestion)
  | committeeInquiryCalc (facts : TaxCommitteeInquiry)
  | electionFundingCalc (facts : PresidentialRace)
  | roadTransfersLawCalc (facts : RoadLedger)
  | transportBudgetsCalc (facts : TransportBudgetsQuestion)
  | cleanupTrustsCalc (facts : CleanupTrustsQuestion)
  | trustAppropriationsCalc (facts : TrustAppropriationsQuestion)
  | mineBenefitsCalc (facts : MineFunding)
  | planClassificationCalc (facts : BenefitTaxPolicy)
  | enrollRightsCalc (facts : EnrollRightsQuestion)
  | mentalParityCalc (facts : ParityCase)
  | billProtectionCalc (facts : MedicalBillKind)
  | providerSafeguardsCalc (facts : ProviderSafeguardsQuestion)
  | pharmacyManagementCalc (facts : PharmacyCycle)
  | lifeContractsCalc (facts : PolicyReview)
  | carePolicyLawCalc (facts : CareContract)
  | publicAndPayrollCalc (facts : PublicAndPayrollQuestion)
  | tribalGovernmentsCalc (facts : TribalGovernmentsQuestion)
  | concessionsLawCalc (facts : LoanMarket)
  | inversionLawCalc (facts : InvertedIssuer)
  | administrativeAuthorityCalc (facts : AdministrativeAuthorityQuestion)
  | agencyDutiesCalc (facts : AgencyDutiesQuestion)
  | taxTermsLawCalc (facts : TitleTopics)
  | payerDocumentsCalc (facts : PayerDocumentsQuestion)
  | yieldDocumentsCalc (facts : YieldDocumentsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | territorialCredits (v : Judgments TradeEffect)
  | summonsTiming (v : Judgments TradeEffect)
  | agencyRemedies (v : Judgments TradeEffect)
  | protectedReviews (v : Judgments TradeEffect)
  | islandAccounts (v : Judgments TradeEffect)
  | committeeInquiry (v : Judgments TradeEffect)
  | electionFunding (v : Judgments TradeEffect)
  | roadTransfersLaw (v : Judgments TradeEffect)
  | transportBudgets (v : Judgments TradeEffect)
  | cleanupTrusts (v : Judgments TradeEffect)
  | trustAppropriations (v : Judgments TradeEffect)
  | mineBenefits (v : Judgments TradeEffect)
  | planClassification (v : Judgments TradeEffect)
  | enrollRights (v : Judgments TradeEffect)
  | mentalParity (v : Judgments TradeEffect)
  | billProtection (v : Judgments TradeEffect)
  | providerSafeguards (v : Judgments TradeEffect)
  | pharmacyManagement (v : Judgments TradeEffect)
  | lifeContracts (v : Judgments TradeEffect)
  | carePolicyLaw (v : Judgments TradeEffect)
  | publicAndPayroll (v : Judgments TradeEffect)
  | tribalGovernments (v : Judgments TradeEffect)
  | concessionsLaw (v : Judgments TradeEffect)
  | inversionLaw (v : Judgments TradeEffect)
  | administrativeAuthority (v : Judgments TradeEffect)
  | agencyDuties (v : Judgments TradeEffect)
  | taxTermsLaw (v : Judgments TradeEffect)
  | payerDocuments (v : Judgments TradeEffect)
  | yieldDocuments (v : Judgments TradeEffect)
  | territorialCreditsCalc (v : IslandBudget)
  | summonsTimingCalc (v : SummonsMeasures)
  | agencyRemediesCalc (v : AgencyResponse)
  | protectedReviewsCalc (v : ReviewControl)
  | islandAccountsCalc (v : IslandSettlement)
  | committeeInquiryCalc (v : JointCommitteePower)
  | electionFundingCalc (v : CampaignMoney)
  | roadTransfersLawCalc (v : RoadBudget)
  | transportBudgetsCalc (v : TransportFund)
  | cleanupTrustsCalc (v : CleanupAccount)
  | trustAppropriationsCalc (v : TreasuryHealthFund)
  | mineBenefitsCalc (v : MineBudget)
  | planClassificationCalc (v : EmployerBenefitsTax)
  | enrollRightsCalc (v : GroupEnrollmentResult)
  | mentalParityCalc (v : ParityResult)
  | billProtectionCalc (v : MedicalSettlement)
  | providerSafeguardsCalc (v : NetworkSafeguard)
  | pharmacyManagementCalc (v : PharmacyStatement)
  | lifeContractsCalc (v : ContractTreatment)
  | carePolicyLawCalc (v : CareTreatment)
  | publicAndPayrollCalc (v : PublicEntityResult)
  | tribalGovernmentsCalc (v : TribalAccountResult)
  | concessionsLawCalc (v : ImputedTransfers)
  | inversionLawCalc (v : InversionBill)
  | administrativeAuthorityCalc (v : AuthorityResult)
  | agencyDutiesCalc (v : AdministrationSchedule)
  | taxTermsLawCalc (v : CodeAnswers)
  | payerDocumentsCalc (v : AnnualPayerResult)
  | yieldDocumentsCalc (v : AnnualPayee)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .territorialCredits x => ByText.fromRule .territorialCredits
      (ReturnsAndCollectionLaw.resolve (territorialCreditsRule c.label) x) _ (territorialCredits_cases c.label x)
  | .summonsTiming x => ByText.fromRule .summonsTiming
      (ReturnsAndCollectionLaw.resolve (summonsTimingRule c.label) x) _ (summonsTiming_cases c.label x)
  | .agencyRemedies x => ByText.fromRule .agencyRemedies
      (ReturnsAndCollectionLaw.resolve (agencyRemediesRule c.label) x) _ (agencyRemedies_cases c.label x)
  | .protectedReviews x => ByText.fromRule .protectedReviews
      (ReturnsAndCollectionLaw.resolve (protectedReviewsRule c.label) x) _ (protectedReviews_cases c.label x)
  | .islandAccounts x => ByText.fromRule .islandAccounts
      (ReturnsAndCollectionLaw.resolve (islandAccountsRule c.label) x) _ (islandAccounts_cases c.label x)
  | .committeeInquiry x => ByText.fromRule .committeeInquiry
      (ReturnsAndCollectionLaw.resolve (committeeInquiryRule c.label) x) _ (committeeInquiry_cases c.label x)
  | .electionFunding x => ByText.fromRule .electionFunding
      (ReturnsAndCollectionLaw.resolve (electionFundingRule c.label) x) _ (electionFunding_cases c.label x)
  | .roadTransfersLaw x => ByText.fromRule .roadTransfersLaw
      (ReturnsAndCollectionLaw.resolve (roadTransfersLawRule c.label) x) _ (roadTransfersLaw_cases c.label x)
  | .transportBudgets x => ByText.fromRule .transportBudgets
      (ReturnsAndCollectionLaw.resolve (transportBudgetsRule c.label) x) _ (transportBudgets_cases c.label x)
  | .cleanupTrusts x => ByText.fromRule .cleanupTrusts
      (ReturnsAndCollectionLaw.resolve (cleanupTrustsRule c.label) x) _ (cleanupTrusts_cases c.label x)
  | .trustAppropriations x => ByText.fromRule .trustAppropriations
      (ReturnsAndCollectionLaw.resolve (trustAppropriationsRule c.label) x) _ (trustAppropriations_cases c.label x)
  | .mineBenefits x => ByText.fromRule .mineBenefits
      (ReturnsAndCollectionLaw.resolve (mineBenefitsRule c.label) x) _ (mineBenefits_cases c.label x)
  | .planClassification x => ByText.fromRule .planClassification
      (ReturnsAndCollectionLaw.resolve (planClassificationRule c.label) x) _ (planClassification_cases c.label x)
  | .enrollRights x => ByText.fromRule .enrollRights
      (ReturnsAndCollectionLaw.resolve (enrollRightsRule c.label) x) _ (enrollRights_cases c.label x)
  | .mentalParity x => ByText.fromRule .mentalParity
      (ReturnsAndCollectionLaw.resolve (mentalParityRule c.label) x) _ (mentalParity_cases c.label x)
  | .billProtection x => ByText.fromRule .billProtection
      (ReturnsAndCollectionLaw.resolve (billProtectionRule c.label) x) _ (billProtection_cases c.label x)
  | .providerSafeguards x => ByText.fromRule .providerSafeguards
      (ReturnsAndCollectionLaw.resolve (providerSafeguardsRule c.label) x) _ (providerSafeguards_cases c.label x)
  | .pharmacyManagement x => ByText.fromRule .pharmacyManagement
      (ReturnsAndCollectionLaw.resolve (pharmacyManagementRule c.label) x) _ (pharmacyManagement_cases c.label x)
  | .lifeContracts x => ByText.fromRule .lifeContracts
      (ReturnsAndCollectionLaw.resolve (lifeContractsRule c.label) x) _ (lifeContracts_cases c.label x)
  | .carePolicyLaw x => ByText.fromRule .carePolicyLaw
      (ReturnsAndCollectionLaw.resolve (carePolicyLawRule c.label) x) _ (carePolicyLaw_cases c.label x)
  | .publicAndPayroll x => ByText.fromRule .publicAndPayroll
      (ReturnsAndCollectionLaw.resolve (publicAndPayrollRule c.label) x) _ (publicAndPayroll_cases c.label x)
  | .tribalGovernments x => ByText.fromRule .tribalGovernments
      (ReturnsAndCollectionLaw.resolve (tribalGovernmentsRule c.label) x) _ (tribalGovernments_cases c.label x)
  | .concessionsLaw x => ByText.fromRule .concessionsLaw
      (ReturnsAndCollectionLaw.resolve (concessionsLawRule c.label) x) _ (concessionsLaw_cases c.label x)
  | .inversionLaw x => ByText.fromRule .inversionLaw
      (ReturnsAndCollectionLaw.resolve (inversionLawRule c.label) x) _ (inversionLaw_cases c.label x)
  | .administrativeAuthority x => ByText.fromRule .administrativeAuthority
      (ReturnsAndCollectionLaw.resolve (administrativeAuthorityRule c.label) x) _ (administrativeAuthority_cases c.label x)
  | .agencyDuties x => ByText.fromRule .agencyDuties
      (ReturnsAndCollectionLaw.resolve (agencyDutiesRule c.label) x) _ (agencyDuties_cases c.label x)
  | .taxTermsLaw x => ByText.fromRule .taxTermsLaw
      (ReturnsAndCollectionLaw.resolve (taxTermsLawRule c.label) x) _ (taxTermsLaw_cases c.label x)
  | .payerDocuments x => ByText.fromRule .payerDocuments
      (ReturnsAndCollectionLaw.resolve (payerDocumentsRule c.label) x) _ (payerDocuments_cases c.label x)
  | .yieldDocuments x => ByText.fromRule .yieldDocuments
      (ReturnsAndCollectionLaw.resolve (yieldDocumentsRule c.label) x) _ (yieldDocuments_cases c.label x)
  | .territorialCreditsCalc x => ByText.fromRule .territorialCreditsCalc
      (ReturnsAndCollectionLaw.resolve (territorialCreditsCalcRule c.label) x) _ (territorialCreditsCalc_exact c.label x)
  | .summonsTimingCalc x => ByText.fromRule .summonsTimingCalc
      (ReturnsAndCollectionLaw.resolve (summonsTimingCalcRule c.label) x) _ (summonsTimingCalc_exact c.label x)
  | .agencyRemediesCalc x => ByText.fromRule .agencyRemediesCalc
      (ReturnsAndCollectionLaw.resolve (agencyRemediesCalcRule c.label) x) _ (agencyRemediesCalc_exact c.label x)
  | .protectedReviewsCalc x => ByText.fromRule .protectedReviewsCalc
      (ReturnsAndCollectionLaw.resolve (protectedReviewsCalcRule c.label) x) _ (protectedReviewsCalc_exact c.label x)
  | .islandAccountsCalc x => ByText.fromRule .islandAccountsCalc
      (ReturnsAndCollectionLaw.resolve (islandAccountsCalcRule c.label) x) _ (islandAccountsCalc_exact c.label x)
  | .committeeInquiryCalc x => ByText.fromRule .committeeInquiryCalc
      (ReturnsAndCollectionLaw.resolve (committeeInquiryCalcRule c.label) x) _ (committeeInquiryCalc_exact c.label x)
  | .electionFundingCalc x => ByText.fromRule .electionFundingCalc
      (ReturnsAndCollectionLaw.resolve (electionFundingCalcRule c.label) x) _ (electionFundingCalc_exact c.label x)
  | .roadTransfersLawCalc x => ByText.fromRule .roadTransfersLawCalc
      (ReturnsAndCollectionLaw.resolve (roadTransfersLawCalcRule c.label) x) _ (roadTransfersLawCalc_exact c.label x)
  | .transportBudgetsCalc x => ByText.fromRule .transportBudgetsCalc
      (ReturnsAndCollectionLaw.resolve (transportBudgetsCalcRule c.label) x) _ (transportBudgetsCalc_exact c.label x)
  | .cleanupTrustsCalc x => ByText.fromRule .cleanupTrustsCalc
      (ReturnsAndCollectionLaw.resolve (cleanupTrustsCalcRule c.label) x) _ (cleanupTrustsCalc_exact c.label x)
  | .trustAppropriationsCalc x => ByText.fromRule .trustAppropriationsCalc
      (ReturnsAndCollectionLaw.resolve (trustAppropriationsCalcRule c.label) x) _ (trustAppropriationsCalc_exact c.label x)
  | .mineBenefitsCalc x => ByText.fromRule .mineBenefitsCalc
      (ReturnsAndCollectionLaw.resolve (mineBenefitsCalcRule c.label) x) _ (mineBenefitsCalc_exact c.label x)
  | .planClassificationCalc x => ByText.fromRule .planClassificationCalc
      (ReturnsAndCollectionLaw.resolve (planClassificationCalcRule c.label) x) _ (planClassificationCalc_exact c.label x)
  | .enrollRightsCalc x => ByText.fromRule .enrollRightsCalc
      (ReturnsAndCollectionLaw.resolve (enrollRightsCalcRule c.label) x) _ (enrollRightsCalc_exact c.label x)
  | .mentalParityCalc x => ByText.fromRule .mentalParityCalc
      (ReturnsAndCollectionLaw.resolve (mentalParityCalcRule c.label) x) _ (mentalParityCalc_exact c.label x)
  | .billProtectionCalc x => ByText.fromRule .billProtectionCalc
      (ReturnsAndCollectionLaw.resolve (billProtectionCalcRule c.label) x) _ (billProtectionCalc_exact c.label x)
  | .providerSafeguardsCalc x => ByText.fromRule .providerSafeguardsCalc
      (ReturnsAndCollectionLaw.resolve (providerSafeguardsCalcRule c.label) x) _ (providerSafeguardsCalc_exact c.label x)
  | .pharmacyManagementCalc x => ByText.fromRule .pharmacyManagementCalc
      (ReturnsAndCollectionLaw.resolve (pharmacyManagementCalcRule c.label) x) _ (pharmacyManagementCalc_exact c.label x)
  | .lifeContractsCalc x => ByText.fromRule .lifeContractsCalc
      (ReturnsAndCollectionLaw.resolve (lifeContractsCalcRule c.label) x) _ (lifeContractsCalc_exact c.label x)
  | .carePolicyLawCalc x => ByText.fromRule .carePolicyLawCalc
      (ReturnsAndCollectionLaw.resolve (carePolicyLawCalcRule c.label) x) _ (carePolicyLawCalc_exact c.label x)
  | .publicAndPayrollCalc x => ByText.fromRule .publicAndPayrollCalc
      (ReturnsAndCollectionLaw.resolve (publicAndPayrollCalcRule c.label) x) _ (publicAndPayrollCalc_exact c.label x)
  | .tribalGovernmentsCalc x => ByText.fromRule .tribalGovernmentsCalc
      (ReturnsAndCollectionLaw.resolve (tribalGovernmentsCalcRule c.label) x) _ (tribalGovernmentsCalc_exact c.label x)
  | .concessionsLawCalc x => ByText.fromRule .concessionsLawCalc
      (ReturnsAndCollectionLaw.resolve (concessionsLawCalcRule c.label) x) _ (concessionsLawCalc_exact c.label x)
  | .inversionLawCalc x => ByText.fromRule .inversionLawCalc
      (ReturnsAndCollectionLaw.resolve (inversionLawCalcRule c.label) x) _ (inversionLawCalc_exact c.label x)
  | .administrativeAuthorityCalc x => ByText.fromRule .administrativeAuthorityCalc
      (ReturnsAndCollectionLaw.resolve (administrativeAuthorityCalcRule c.label) x) _ (administrativeAuthorityCalc_exact c.label x)
  | .agencyDutiesCalc x => ByText.fromRule .agencyDutiesCalc
      (ReturnsAndCollectionLaw.resolve (agencyDutiesCalcRule c.label) x) _ (agencyDutiesCalc_exact c.label x)
  | .taxTermsLawCalc x => ByText.fromRule .taxTermsLawCalc
      (ReturnsAndCollectionLaw.resolve (taxTermsLawCalcRule c.label) x) _ (taxTermsLawCalc_exact c.label x)
  | .payerDocumentsCalc x => ByText.fromRule .payerDocumentsCalc
      (ReturnsAndCollectionLaw.resolve (payerDocumentsCalcRule c.label) x) _ (payerDocumentsCalc_exact c.label x)
  | .yieldDocumentsCalc x => ByText.fromRule .yieldDocumentsCalc
      (ReturnsAndCollectionLaw.resolve (yieldDocumentsCalcRule c.label) x) _ (yieldDocumentsCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsTerritorialCreditsLaw

import TaxLaw.AdditionalValueAndTaxLetters
import TaxLaw.AggregationOfPlanBenefitsLetters
import TaxLaw.CompensationForBothReturns
import TaxLaw.CorporateEarningsAmountsFromEmployerPlansTexts
import TaxLaw.CorporateYearWithConsent
import TaxLaw.CurrentREITIncomeLetters
import TaxLaw.DatesAndHomeClaimsLetters
import TaxLaw.DealerAssetYearLetters
import TaxLaw.DomesticRecipientReturns
import TaxLaw.EarnedAndPrepaidIncomeLetters
import TaxLaw.ForeignIncomeBothReturns
import TaxLaw.FundShareTaxPeriodsLetters
import TaxLaw.HybridPaymentAccounts
import TaxLaw.InstallationAndRetrofitLetters
import TaxLaw.InstallmentsAndNoteTransfersLetters
import TaxLaw.InsurerOnBothBooks
import TaxLaw.InvestmentDividendYearsLetters
import TaxLaw.LiquidationYearAccounts
import TaxLaw.MortgageInstrumentsLetters
import TaxLaw.MoveOrRebuildLetters
import TaxLaw.OrderedBusinessLossLetters
import TaxLaw.ParcelAppraisalBasesLetters
import TaxLaw.ParkDeedAndJointLetters
import TaxLaw.PartnersInBusinessLetters
import TaxLaw.PartnershipEntrantsLetters
import TaxLaw.ProgressInConstructionLetters
import TaxLaw.QualifiedEmployeeTrustLetters
import TaxLaw.REITAssetRequirementsLetters
import TaxLaw.RelatedPurchaseReturns
import TaxLaw.ReservesUponElectionLetters
import TaxLaw.SaleOrMoveDateLetters
import TaxLaw.StateEventsOnTwoReturns
import TaxLaw.SupplementTaxReliefLetters
import TaxLaw.TargetWithDeemedSale
import TaxLaw.TransferAndResetLetters
import TaxLaw.TrustAndContractDistributionsLetters
import TaxLaw.YearAndReceiptChoiceLetters
import TaxLaw.YearOfCompanyPayments
import TaxLaw.YearOfStapledReturns
namespace TaxLaw.CorporateEarningsAmountsFromEmployerPlansLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | amountsFromEmployerPlans (facts : TrustAndContractDistributionsQuery)
  | pensionEmployerTerms (facts : AggregationOfPlanBenefitsQuery)
  | employeeTrustQualification (facts : QualifiedEmployeeTrustQuery)
  | bookMethodsAndChanges (facts : YearAndReceiptChoiceQuery)
  | incomeFromInstalmentSales (facts : InstallmentsAndNoteTransfersQuery)
  | annualReceiptAndPrepayments (facts : EarnedAndPrepaidIncomeQuery)
  | incomeOnLongContracts (facts : ProgressInConstructionQuery)
  | postRiskLossOrders (facts : OrderedBusinessLossQuery)
  | taxesOnElectedFunds (facts : ReservesUponElectionQuery)
  | marketValuesByPeriod (facts : DealerAssetYearQuery)
  | allocatingToPartners (facts : PartnersInBusinessQuery)
  | partnerPropertyTransfers (facts : PartnershipEntrantsQuery)
  | regimeForInvestmentFunds (facts : InvestmentDividendYearsQuery)
  | fundTaxAndReports (facts : FundShareTaxPeriodsQuery)
  | mortgageInterestsAndLevies (facts : MortgageInstrumentsQuery)
  | realtyEligibilityYear (facts : REITAssetRequirementsQuery)
  | trustIncomeRecords (facts : CurrentREITIncomeQuery)
  | californiaLienValuation (facts : ParcelAppraisalBasesQuery)
  | ownersEntitiesAndLeases (facts : TransferAndResetQuery)
  | parksAndCoresidents (facts : ParkDeedAndJointQuery)
  | familyPropertyTransferDate (facts : DatesAndHomeClaimsQuery)
  | substituteRealtyAfterLoss (facts : MoveOrRebuildQuery)
  | baseTransferToResidence (facts : SaleOrMoveDateQuery)
  | excludeNewConstruction (facts : InstallationAndRetrofitQuery)
  | supplementalValuesByRoll (facts : AdditionalValueAndTaxQuery)
  | supplementExemptionAndAppeal (facts : SupplementTaxReliefQuery)
  | employerBasisReturns (facts : TraditionalEmployerPayment)
  | bothInstallments (facts : SaleInTwoBooks)
  | rentalLossLaws (facts : RentalLossInput)
  | memberTaxBasis (facts : PartnerEvents)
  | municipalFundBoth (facts : InterestDividendBooks)
  | inventoryTaxBoth (facts : TrustLedgers)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | amountsFromEmployerPlans (v : Judgments Effect)
  | pensionEmployerTerms (v : Judgments Effect)
  | employeeTrustQualification (v : Judgments Effect)
  | bookMethodsAndChanges (v : Judgments Effect)
  | incomeFromInstalmentSales (v : Judgments Effect)
  | annualReceiptAndPrepayments (v : Judgments Effect)
  | incomeOnLongContracts (v : Judgments Effect)
  | postRiskLossOrders (v : Judgments Effect)
  | taxesOnElectedFunds (v : Judgments Effect)
  | marketValuesByPeriod (v : Judgments Effect)
  | allocatingToPartners (v : Judgments Effect)
  | partnerPropertyTransfers (v : Judgments Effect)
  | regimeForInvestmentFunds (v : Judgments Effect)
  | fundTaxAndReports (v : Judgments Effect)
  | mortgageInterestsAndLevies (v : Judgments Effect)
  | realtyEligibilityYear (v : Judgments Effect)
  | trustIncomeRecords (v : Judgments Effect)
  | californiaLienValuation (v : Judgments Effect)
  | ownersEntitiesAndLeases (v : Judgments Effect)
  | parksAndCoresidents (v : Judgments Effect)
  | familyPropertyTransferDate (v : Judgments Effect)
  | substituteRealtyAfterLoss (v : Judgments Effect)
  | baseTransferToResidence (v : Judgments Effect)
  | excludeNewConstruction (v : Judgments Effect)
  | supplementalValuesByRoll (v : Judgments Effect)
  | supplementExemptionAndAppeal (v : Judgments Effect)
  | employerBasisReturns (v : JointDistributionIncome)
  | bothInstallments (v : InstallmentReports)
  | rentalLossLaws (v : SplitRealtyLoss)
  | memberTaxBasis (v : SaleLedgers)
  | municipalFundBoth (v : TaxedFundAndInterest)
  | inventoryTaxBoth (v : TrustTaxPair)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .amountsFromEmployerPlans x => ByText.fromRule .amountsFromEmployerPlans
      (ReturnsAndCollectionLaw.resolve (amountsFromEmployerPlansRule c.label) x) _ (amountsFromEmployerPlans_cases c.label x)
  | .pensionEmployerTerms x => ByText.fromRule .pensionEmployerTerms
      (ReturnsAndCollectionLaw.resolve (pensionEmployerTermsRule c.label) x) _ (pensionEmployerTerms_cases c.label x)
  | .employeeTrustQualification x => ByText.fromRule .employeeTrustQualification
      (ReturnsAndCollectionLaw.resolve (employeeTrustQualificationRule c.label) x) _ (employeeTrustQualification_cases c.label x)
  | .bookMethodsAndChanges x => ByText.fromRule .bookMethodsAndChanges
      (ReturnsAndCollectionLaw.resolve (bookMethodsAndChangesRule c.label) x) _ (bookMethodsAndChanges_cases c.label x)
  | .incomeFromInstalmentSales x => ByText.fromRule .incomeFromInstalmentSales
      (ReturnsAndCollectionLaw.resolve (incomeFromInstalmentSalesRule c.label) x) _ (incomeFromInstalmentSales_cases c.label x)
  | .annualReceiptAndPrepayments x => ByText.fromRule .annualReceiptAndPrepayments
      (ReturnsAndCollectionLaw.resolve (annualReceiptAndPrepaymentsRule c.label) x) _ (annualReceiptAndPrepayments_cases c.label x)
  | .incomeOnLongContracts x => ByText.fromRule .incomeOnLongContracts
      (ReturnsAndCollectionLaw.resolve (incomeOnLongContractsRule c.label) x) _ (incomeOnLongContracts_cases c.label x)
  | .postRiskLossOrders x => ByText.fromRule .postRiskLossOrders
      (ReturnsAndCollectionLaw.resolve (postRiskLossOrdersRule c.label) x) _ (postRiskLossOrders_cases c.label x)
  | .taxesOnElectedFunds x => ByText.fromRule .taxesOnElectedFunds
      (ReturnsAndCollectionLaw.resolve (taxesOnElectedFundsRule c.label) x) _ (taxesOnElectedFunds_cases c.label x)
  | .marketValuesByPeriod x => ByText.fromRule .marketValuesByPeriod
      (ReturnsAndCollectionLaw.resolve (marketValuesByPeriodRule c.label) x) _ (marketValuesByPeriod_cases c.label x)
  | .allocatingToPartners x => ByText.fromRule .allocatingToPartners
      (ReturnsAndCollectionLaw.resolve (allocatingToPartnersRule c.label) x) _ (allocatingToPartners_cases c.label x)
  | .partnerPropertyTransfers x => ByText.fromRule .partnerPropertyTransfers
      (ReturnsAndCollectionLaw.resolve (partnerPropertyTransfersRule c.label) x) _ (partnerPropertyTransfers_cases c.label x)
  | .regimeForInvestmentFunds x => ByText.fromRule .regimeForInvestmentFunds
      (ReturnsAndCollectionLaw.resolve (regimeForInvestmentFundsRule c.label) x) _ (regimeForInvestmentFunds_cases c.label x)
  | .fundTaxAndReports x => ByText.fromRule .fundTaxAndReports
      (ReturnsAndCollectionLaw.resolve (fundTaxAndReportsRule c.label) x) _ (fundTaxAndReports_cases c.label x)
  | .mortgageInterestsAndLevies x => ByText.fromRule .mortgageInterestsAndLevies
      (ReturnsAndCollectionLaw.resolve (mortgageInterestsAndLeviesRule c.label) x) _ (mortgageInterestsAndLevies_cases c.label x)
  | .realtyEligibilityYear x => ByText.fromRule .realtyEligibilityYear
      (ReturnsAndCollectionLaw.resolve (realtyEligibilityYearRule c.label) x) _ (realtyEligibilityYear_cases c.label x)
  | .trustIncomeRecords x => ByText.fromRule .trustIncomeRecords
      (ReturnsAndCollectionLaw.resolve (trustIncomeRecordsRule c.label) x) _ (trustIncomeRecords_cases c.label x)
  | .californiaLienValuation x => ByText.fromRule .californiaLienValuation
      (ReturnsAndCollectionLaw.resolve (californiaLienValuationRule c.label) x) _ (californiaLienValuation_cases c.label x)
  | .ownersEntitiesAndLeases x => ByText.fromRule .ownersEntitiesAndLeases
      (ReturnsAndCollectionLaw.resolve (ownersEntitiesAndLeasesRule c.label) x) _ (ownersEntitiesAndLeases_cases c.label x)
  | .parksAndCoresidents x => ByText.fromRule .parksAndCoresidents
      (ReturnsAndCollectionLaw.resolve (parksAndCoresidentsRule c.label) x) _ (parksAndCoresidents_cases c.label x)
  | .familyPropertyTransferDate x => ByText.fromRule .familyPropertyTransferDate
      (ReturnsAndCollectionLaw.resolve (familyPropertyTransferDateRule c.label) x) _ (familyPropertyTransferDate_cases c.label x)
  | .substituteRealtyAfterLoss x => ByText.fromRule .substituteRealtyAfterLoss
      (ReturnsAndCollectionLaw.resolve (substituteRealtyAfterLossRule c.label) x) _ (substituteRealtyAfterLoss_cases c.label x)
  | .baseTransferToResidence x => ByText.fromRule .baseTransferToResidence
      (ReturnsAndCollectionLaw.resolve (baseTransferToResidenceRule c.label) x) _ (baseTransferToResidence_cases c.label x)
  | .excludeNewConstruction x => ByText.fromRule .excludeNewConstruction
      (ReturnsAndCollectionLaw.resolve (excludeNewConstructionRule c.label) x) _ (excludeNewConstruction_cases c.label x)
  | .supplementalValuesByRoll x => ByText.fromRule .supplementalValuesByRoll
      (ReturnsAndCollectionLaw.resolve (supplementalValuesByRollRule c.label) x) _ (supplementalValuesByRoll_cases c.label x)
  | .supplementExemptionAndAppeal x => ByText.fromRule .supplementExemptionAndAppeal
      (ReturnsAndCollectionLaw.resolve (supplementExemptionAndAppealRule c.label) x) _ (supplementExemptionAndAppeal_cases c.label x)
  | .employerBasisReturns x => ByText.fromRule .employerBasisReturns
      (ReturnsAndCollectionLaw.resolve (employerBasisReturns c.label) x) _ (employerBasisReturns_cases c.label x)
  | .bothInstallments x => ByText.fromRule .bothInstallments
      (ReturnsAndCollectionLaw.resolve (bothInstallmentsRule c.label) x) _ (bothInstallments_cases c.label x)
  | .rentalLossLaws x => ByText.fromRule .rentalLossLaws
      (ReturnsAndCollectionLaw.resolve (rentalLossLawsRule c.label) x) _ (rentalLossLaws_cases c.label x)
  | .memberTaxBasis x => ByText.fromRule .memberTaxBasis
      (ReturnsAndCollectionLaw.resolve (memberTaxBasisRule c.label) x) _ (memberTaxBasis_cases c.label x)
  | .municipalFundBoth x => ByText.fromRule .municipalFundBoth
      (ReturnsAndCollectionLaw.resolve (municipalFundBothRule c.label) x) _ (municipalFundBoth_cases c.label x)
  | .inventoryTaxBoth x => ByText.fromRule .inventoryTaxBoth
      (ReturnsAndCollectionLaw.resolve (inventoryTaxBothRule c.label) x) _ (inventoryTaxBoth_cases c.label x)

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
end TaxLaw.CorporateEarningsAmountsFromEmployerPlansLaw

import TaxLaw.AssistedThriftRegimes
import TaxLaw.CompensationForBothReturns
import TaxLaw.ComputingSourceByItem
import TaxLaw.ContractReserveRules
import TaxLaw.ControlledEarningsReadings
import TaxLaw.CorporateEarningsShareholderDividendsTexts
import TaxLaw.CorporateYearWithConsent
import TaxLaw.CrossBorderPremiumReadings
import TaxLaw.DomesticRecipientReturns
import TaxLaw.ExporterGroupReturn
import TaxLaw.ForeignCompanyRegimes
import TaxLaw.ForeignDistributionReadings
import TaxLaw.ForeignIncomeBothReturns
import TaxLaw.ForeignLevyReadings
import TaxLaw.ForeignLimitReadings
import TaxLaw.ForeignShareTests
import TaxLaw.HybridPaymentAccounts
import TaxLaw.InsurerOnBothBooks
import TaxLaw.LeavingOwnerRules
import TaxLaw.LifeCarrierRules
import TaxLaw.LiquidationYearAccounts
import TaxLaw.NonlifeSchedules
import TaxLaw.OverseasPayRules
import TaxLaw.RelatedPurchaseReturns
import TaxLaw.ResourceRightsCases
import TaxLaw.StateEventsOnTwoReturns
import TaxLaw.TargetWithDeemedSale
import TaxLaw.WaterEdgeAndTestedProfit
import TaxLaw.YearOfCompanyPayments
import TaxLaw.YearOfStapledReturns
namespace TaxLaw.CorporateEarningsShareholderDividendsLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | shareholderDividends (facts : CorporateReceipt)
  | recipientProperty (facts : PropertyQuestion)
  | redemptionExchange (facts : RedemptionExchange)
  | estateShares (facts : EstateStock)
  | relatedCompanies (facts : RelatedStockTopic)
  | endingRecipients (facts : EndingRecipient)
  | endingProperties (facts : LiquidationPropertyTopic)
  | purchasedCompanies (facts : PurchaseTopic)
  | hybridDeductions (facts : HybridTopic)
  | linkedOwnership (facts : LinkedGroupFacts)
  | controlAwards (facts : ChangeOfControlQuestion)
  | closingCredits (facts : ClosingCredits)
  | firstBusinessYears (facts : StartingYears)
  | restorationYears (facts : RestorationCase)
  | interestByChapter (facts : InterestByChapter)
  | insuranceStatements (facts : StatutoryInsurance)
  | lifeCarrier (facts : LifeCarrierQuestions)
  | insuranceReserves (facts : ContractsAndReserves)
  | crossBorderPremiums (facts : CrossBorderCarrierIssue)
  | nonlifeSchedules (facts : NonlifeScheduleIssue)
  | internationalSources (facts : SourceIssue)
  | overseasTaxPayment (facts : ForeignPaymentIssue)
  | foreignCeilings (facts : SeparateCreditIssues)
  | foreignDuties (facts : ForeignCompanyDuties)
  | thriftRules (facts : BankIncomeCases)
  | resourcePairs (facts : ResourceRightsIssues)
  | earningsAbroad (facts : ForeignPayIssues)
  | departingOwners (facts : LeavingTaxQuestions)
  | foreignOwnership (facts : ForeignOwnerIssues)
  | paidBefore (facts : EarlierForeignEarnings)
  | operatingDeficits (facts : RestrictedEarnings)
  | domesticReceipt (facts : DomesticReceiptYear)
  | familyBuyback (facts : CashExitYear)
  | relatedHolder (facts : IntercompanyCashSale)
  | endingAccounts (facts : WindupYear)
  | deemedSaleReturns (facts : PurchaseTaxYear)
  | hybridCharges (facts : HybridTaxYear)
  | linkedTax (facts : StapledTrades)
  | paidBonuses (facts : AnnualParachute)
  | corporationActivity (facts : EventReturn)
  | insurerOnBothBooks (facts : EarningsOfInsurer)
  | reportedLifeYear (facts : DomesticLifeYear)
  | valuedPolicyYear (facts : PolicyReturn)
  | policyAcquisitionYear (facts : AllocatedLife)
  | nonlifeAnnual (facts : NonlifeTaxpayer)
  | productionCredit (facts : ForeignProductionYear)
  | foreignCompanyPair (facts : CombinedBranchBooks)
  | pairedCoal (facts : CompanyCoal)
  | bothWages (facts : ResidentOverseasWages)
  | formerAndGifts (facts : ExitEvents)
  | priorIncome (facts : SoleForeignInvestor)
  | combinedForeignProfit (facts : SingleCFCBusiness)
  | combinedExport (facts : ParentAndDISC)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | shareholderDividends (v : Judgments Effect)
  | recipientProperty (v : Judgments Effect)
  | redemptionExchange (v : Judgments Effect)
  | estateShares (v : Judgments Effect)
  | relatedCompanies (v : Judgments Effect)
  | endingRecipients (v : Judgments Effect)
  | endingProperties (v : Judgments Effect)
  | purchasedCompanies (v : Judgments Effect)
  | hybridDeductions (v : Judgments Effect)
  | linkedOwnership (v : Judgments Effect)
  | controlAwards (v : Judgments Effect)
  | closingCredits (v : Judgments Effect)
  | firstBusinessYears (v : Judgments Effect)
  | restorationYears (v : Judgments Effect)
  | interestByChapter (v : Judgments Effect)
  | insuranceStatements (v : Judgments Effect)
  | lifeCarrier (v : Judgments Effect)
  | insuranceReserves (v : Judgments Effect)
  | crossBorderPremiums (v : Judgments Effect)
  | nonlifeSchedules (v : Judgments Effect)
  | internationalSources (v : Judgments Effect)
  | overseasTaxPayment (v : Judgments Effect)
  | foreignCeilings (v : Judgments Effect)
  | foreignDuties (v : Judgments Effect)
  | thriftRules (v : Judgments Effect)
  | resourcePairs (v : Judgments Effect)
  | earningsAbroad (v : Judgments Effect)
  | departingOwners (v : Judgments Effect)
  | foreignOwnership (v : Judgments Effect)
  | paidBefore (v : Judgments Effect)
  | operatingDeficits (v : Judgments Effect)
  | domesticReceipt (v : RecipientTax)
  | familyBuyback (v : CashExitReturns)
  | relatedHolder (v : RelatedHolderTaxes)
  | endingAccounts (v : FinalTaxAccounts)
  | deemedSaleReturns (v : TargetYearAmounts)
  | hybridCharges (v : HybridAccounts)
  | linkedTax (v : StapledReturns)
  | paidBonuses (v : ParachuteTaxLines)
  | corporationActivity (v : ActivityAssessment)
  | insurerOnBothBooks (v : InsuranceDeductionTotals)
  | reportedLifeYear (v : DomesticLifeBill)
  | valuedPolicyYear (v : ValuedPolicyTax)
  | policyAcquisitionYear (v : DomesticLifeBill)
  | nonlifeAnnual (v : NonlifeTaxes)
  | productionCredit (v : ProductionTaxes)
  | foreignCompanyPair (v : TwoBranchTaxes)
  | pairedCoal (v : CoalTaxes)
  | bothWages (v : TaxOnOverseasWages)
  | formerAndGifts (v : TaxAtDeparture)
  | priorIncome (v : PriorIncomeReturn)
  | combinedForeignProfit (v : CorporationWithOneCFC)
  | combinedExport (v : ExportGroupLiability)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .shareholderDividends x => ByText.fromRule .shareholderDividends
      (ReturnsAndCollectionLaw.resolve (shareholderDividendsRule c.label) x) _ (shareholderDividends_cases c.label x)
  | .recipientProperty x => ByText.fromRule .recipientProperty
      (ReturnsAndCollectionLaw.resolve (recipientPropertyRule c.label) x) _ (recipientProperty_cases c.label x)
  | .redemptionExchange x => ByText.fromRule .redemptionExchange
      (ReturnsAndCollectionLaw.resolve (redemptionExchangeRule c.label) x) _ (redemptionExchange_cases c.label x)
  | .estateShares x => ByText.fromRule .estateShares
      (ReturnsAndCollectionLaw.resolve (estateSharesRule c.label) x) _ (estateShares_cases c.label x)
  | .relatedCompanies x => ByText.fromRule .relatedCompanies
      (ReturnsAndCollectionLaw.resolve (relatedCompaniesRule c.label) x) _ (relatedCompanies_cases c.label x)
  | .endingRecipients x => ByText.fromRule .endingRecipients
      (ReturnsAndCollectionLaw.resolve (endingRecipientsRule c.label) x) _ (endingRecipients_cases c.label x)
  | .endingProperties x => ByText.fromRule .endingProperties
      (ReturnsAndCollectionLaw.resolve (endingPropertiesRule c.label) x) _ (endingProperties_cases c.label x)
  | .purchasedCompanies x => ByText.fromRule .purchasedCompanies
      (ReturnsAndCollectionLaw.resolve (purchasedCompaniesRule c.label) x) _ (purchasedCompanies_cases c.label x)
  | .hybridDeductions x => ByText.fromRule .hybridDeductions
      (ReturnsAndCollectionLaw.resolve (hybridDeductionsRule c.label) x) _ (hybridDeductions_cases c.label x)
  | .linkedOwnership x => ByText.fromRule .linkedOwnership
      (ReturnsAndCollectionLaw.resolve (linkedOwnershipRule c.label) x) _ (linkedOwnership_cases c.label x)
  | .controlAwards x => ByText.fromRule .controlAwards
      (ReturnsAndCollectionLaw.resolve (controlAwardsRule c.label) x) _ (controlAwards_cases c.label x)
  | .closingCredits x => ByText.fromRule .closingCredits
      (ReturnsAndCollectionLaw.resolve (closingCreditsRule c.label) x) _ (closingCredits_cases c.label x)
  | .firstBusinessYears x => ByText.fromRule .firstBusinessYears
      (ReturnsAndCollectionLaw.resolve (firstBusinessYearsRule c.label) x) _ (firstBusinessYears_cases c.label x)
  | .restorationYears x => ByText.fromRule .restorationYears
      (ReturnsAndCollectionLaw.resolve (restorationYearsRule c.label) x) _ (restorationYears_cases c.label x)
  | .interestByChapter x => ByText.fromRule .interestByChapter
      (ReturnsAndCollectionLaw.resolve (interestByChapterRule c.label) x) _ (interestByChapter_cases c.label x)
  | .insuranceStatements x => ByText.fromRule .insuranceStatements
      (ReturnsAndCollectionLaw.resolve (insuranceStatementsRule c.label) x) _ (insuranceStatements_cases c.label x)
  | .lifeCarrier x => ByText.fromRule .lifeCarrier
      (ReturnsAndCollectionLaw.resolve (lifeCarrierRule c.label) x) _ (lifeCarrier_cases c.label x)
  | .insuranceReserves x => ByText.fromRule .insuranceReserves
      (ReturnsAndCollectionLaw.resolve (insuranceReservesRule c.label) x) _ (insuranceReserves_cases c.label x)
  | .crossBorderPremiums x => ByText.fromRule .crossBorderPremiums
      (ReturnsAndCollectionLaw.resolve (crossBorderPremiumsRule c.label) x) _ (crossBorderPremiums_cases c.label x)
  | .nonlifeSchedules x => ByText.fromRule .nonlifeSchedules
      (ReturnsAndCollectionLaw.resolve (nonlifeSchedulesRule c.label) x) _ (nonlifeSchedules_cases c.label x)
  | .internationalSources x => ByText.fromRule .internationalSources
      (ReturnsAndCollectionLaw.resolve (internationalSourcesRule c.label) x) _ (internationalSources_cases c.label x)
  | .overseasTaxPayment x => ByText.fromRule .overseasTaxPayment
      (ReturnsAndCollectionLaw.resolve (overseasTaxPaymentRule c.label) x) _ (overseasTaxPayment_cases c.label x)
  | .foreignCeilings x => ByText.fromRule .foreignCeilings
      (ReturnsAndCollectionLaw.resolve (foreignCeilingsRule c.label) x) _ (foreignCeilings_cases c.label x)
  | .foreignDuties x => ByText.fromRule .foreignDuties
      (ReturnsAndCollectionLaw.resolve (foreignDutiesRule c.label) x) _ (foreignDuties_cases c.label x)
  | .thriftRules x => ByText.fromRule .thriftRules
      (ReturnsAndCollectionLaw.resolve (thriftRulesRule c.label) x) _ (thriftRules_cases c.label x)
  | .resourcePairs x => ByText.fromRule .resourcePairs
      (ReturnsAndCollectionLaw.resolve (resourcePairsRule c.label) x) _ (resourcePairs_cases c.label x)
  | .earningsAbroad x => ByText.fromRule .earningsAbroad
      (ReturnsAndCollectionLaw.resolve (earningsAbroadRule c.label) x) _ (earningsAbroad_cases c.label x)
  | .departingOwners x => ByText.fromRule .departingOwners
      (ReturnsAndCollectionLaw.resolve (departingOwnersRule c.label) x) _ (departingOwners_cases c.label x)
  | .foreignOwnership x => ByText.fromRule .foreignOwnership
      (ReturnsAndCollectionLaw.resolve (foreignOwnershipRule c.label) x) _ (foreignOwnership_cases c.label x)
  | .paidBefore x => ByText.fromRule .paidBefore
      (ReturnsAndCollectionLaw.resolve (paidBeforeRule c.label) x) _ (paidBefore_cases c.label x)
  | .operatingDeficits x => ByText.fromRule .operatingDeficits
      (ReturnsAndCollectionLaw.resolve (operatingDeficitsRule c.label) x) _ (operatingDeficits_cases c.label x)
  | .domesticReceipt x => ByText.fromRule .domesticReceipt
      (ReturnsAndCollectionLaw.resolve (domesticReceiptRule c.label) x) _ (domesticReceipt_cases c.label x)
  | .familyBuyback x => ByText.fromRule .familyBuyback
      (ReturnsAndCollectionLaw.resolve (familyBuybackRule c.label) x) _ (familyBuyback_cases c.label x)
  | .relatedHolder x => ByText.fromRule .relatedHolder
      (ReturnsAndCollectionLaw.resolve (relatedHolderRule c.label) x) _ (relatedHolder_cases c.label x)
  | .endingAccounts x => ByText.fromRule .endingAccounts
      (ReturnsAndCollectionLaw.resolve (endingAccountsRule c.label) x) _ (endingAccounts_cases c.label x)
  | .deemedSaleReturns x => ByText.fromRule .deemedSaleReturns
      (ReturnsAndCollectionLaw.resolve (deemedSaleReturnsRule c.label) x) _ (deemedSaleReturns_cases c.label x)
  | .hybridCharges x => ByText.fromRule .hybridCharges
      (ReturnsAndCollectionLaw.resolve (hybridChargesRule c.label) x) _ (hybridCharges_cases c.label x)
  | .linkedTax x => ByText.fromRule .linkedTax
      (ReturnsAndCollectionLaw.resolve (linkedTaxRule c.label) x) _ (linkedTax_cases c.label x)
  | .paidBonuses x => ByText.fromRule .paidBonuses
      (ReturnsAndCollectionLaw.resolve (paidBonusesRule c.label) x) _ (paidBonuses_cases c.label x)
  | .corporationActivity x => ByText.fromRule .corporationActivity
      (ReturnsAndCollectionLaw.resolve (corporationActivityRule c.label) x) _ (corporationActivity_cases c.label x)
  | .insurerOnBothBooks x => ByText.fromRule .insurerOnBothBooks
      (ReturnsAndCollectionLaw.resolve (insurerOnBothBooksRule c.label) x) _ (insurerOnBothBooks_cases c.label x)
  | .reportedLifeYear x => ByText.fromRule .reportedLifeYear
      (ReturnsAndCollectionLaw.resolve (reportedLifeYearRule c.label) x) _ (reportedLifeYear_cases c.label x)
  | .valuedPolicyYear x => ByText.fromRule .valuedPolicyYear
      (ReturnsAndCollectionLaw.resolve (valuedPolicyYearRule c.label) x) _ (valuedPolicyYear_cases c.label x)
  | .policyAcquisitionYear x => ByText.fromRule .policyAcquisitionYear
      (ReturnsAndCollectionLaw.resolve (policyAcquisitionYearRule c.label) x) _ (policyAcquisitionYear_cases c.label x)
  | .nonlifeAnnual x => ByText.fromRule .nonlifeAnnual
      (ReturnsAndCollectionLaw.resolve (nonlifeAnnualRule c.label) x) _ (nonlifeAnnual_cases c.label x)
  | .productionCredit x => ByText.fromRule .productionCredit
      (ReturnsAndCollectionLaw.resolve (productionCreditRule c.label) x) _ (productionCredit_cases c.label x)
  | .foreignCompanyPair x => ByText.fromRule .foreignCompanyPair
      (ReturnsAndCollectionLaw.resolve (foreignCompanyPairRule c.label) x) _ (foreignCompanyPair_cases c.label x)
  | .pairedCoal x => ByText.fromRule .pairedCoal
      (ReturnsAndCollectionLaw.resolve (pairedCoalRule c.label) x) _ (pairedCoal_cases c.label x)
  | .bothWages x => ByText.fromRule .bothWages
      (ReturnsAndCollectionLaw.resolve (bothWagesRule c.label) x) _ (bothWages_cases c.label x)
  | .formerAndGifts x => ByText.fromRule .formerAndGifts
      (ReturnsAndCollectionLaw.resolve (formerAndGiftsRule c.label) x) _ (formerAndGifts_cases c.label x)
  | .priorIncome x => ByText.fromRule .priorIncome
      (ReturnsAndCollectionLaw.resolve (priorIncomeRule c.label) x) _ (priorIncome_cases c.label x)
  | .combinedForeignProfit x => ByText.fromRule .combinedForeignProfit
      (ReturnsAndCollectionLaw.resolve (combinedForeignProfitRule c.label) x) _ (combinedForeignProfit_cases c.label x)
  | .combinedExport x => ByText.fromRule .combinedExport
      (ReturnsAndCollectionLaw.resolve (combinedExportRule c.label) x) _ (combinedExport_cases c.label x)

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
end TaxLaw.CorporateEarningsShareholderDividendsLaw

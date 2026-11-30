import TaxLaw.AcquiredGainAndExistingLoss
import TaxLaw.BranchAndFranchiseReturns
import TaxLaw.CalifornianShareOfGroup
import TaxLaw.CarryAndElectionInOneYear
import TaxLaw.CompanyStockDividends
import TaxLaw.CompensationForBothReturns
import TaxLaw.CorporateEarningsTexts
import TaxLaw.CorporateInsurerAdjustments
import TaxLaw.CorporateInterestCharacter
import TaxLaw.CreditFromProduction
import TaxLaw.DeficiencyDividends
import TaxLaw.DistributionInBothSystems
import TaxLaw.DomesticRecipientReturns
import TaxLaw.ExporterGroupReturn
import TaxLaw.FireSettlementConditions
import TaxLaw.ForeignIncomeBothReturns
import TaxLaw.ForeignTransferAdoption
import TaxLaw.HoldingExclusionsAndShares
import TaxLaw.HybridPaymentAccounts
import TaxLaw.InsurerOnBothBooks
import TaxLaw.LiquidationYearAccounts
import TaxLaw.OneFormationPool
import TaxLaw.OwnershipChangeReturns
import TaxLaw.PersonalHoldingIncome
import TaxLaw.RelatedPurchaseReturns
import TaxLaw.ReorganizationConsideration
import TaxLaw.SpinRecognitionAndBasis
import TaxLaw.StateEventsOnTwoReturns
import TaxLaw.StateExcessDisasterReturns
import TaxLaw.StockAndPropertyBasis
import TaxLaw.TargetWithDeemedSale
import TaxLaw.TaxableReorganizationTests
import TaxLaw.TransitionAndOperatingTax
import TaxLaw.WaterEdgeAndTestedProfit
import TaxLaw.YearOfCompanyPayments
import TaxLaw.YearOfStapledReturns
namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | additionalTaxes (facts : SurtaxQuestion)
  | paidDividends (facts : DividendQuestion)
  | deficiencyDividends (facts : ClaimQuestion)
  | companyBases (facts : CompanyBases)
  | holdingCharacter (facts : CharacterQuestion)
  | corporateDRD (facts : DividendReceived)
  | companyAllowances (facts : SpecialAllowance)
  | waterInvestment (facts : WaterQuestion)
  | stockEntitlements (facts : StockDistribution)
  | profitsAndPayout (facts : DistributingCompany)
  | payoutAdoption (facts : AdoptionCase)
  | debtCharacter (facts : CharacterCase)
  | overseasContributions (facts : OffshoreCase)
  | foundersExchange (facts : FormationCase)
  | exchangedBasis (facts : CarryCase)
  | reorganizationReceipts (facts : PlanReceiptQuestion)
  | divisionAndAcquisition (facts : SpinCase)
  | stateInsurer (facts : InsurerQuestion)
  | holdingsAndGroup (facts : CloselyHeldCase)
  | companyBusinessTests (facts : BusinessPresence)
  | companyAnnualFloor (facts : MinimumQuestionCA)
  | annualIssuerRates (facts : IssuerPeriodCase)
  | issuerClosingCredits (facts : IssuerEndCase)
  | companyEstimateRefund (facts : AdjustmentCase)
  | stateCompanyEstimates (facts : StateEstimateCase)
  | corporateFederalRisk (facts : FederalAdvanceCase)
  | companyEstimateRisk (facts : FTBPaymentCase)
  | mergerDefinitions (facts : TransferRouteCase)
  | predecessorItems (facts : SuccessionCase)
  | changesAndLosses (facts : LossChangeQuestion)
  | limitedCreditsAndGains (facts : OtherCarryQuestion)
  | companyCharges (facts : CorporateCharges)
  | shareholderAttribution (facts : AttributionTopic)
  | retentionTax (facts : AnnualCompany)
  | internationalCompanyTax (facts : CrossBorderCompany)
  | distributionTax (facts : ClosingAccounts)
  | outboundAssetTax (facts : CompanyAssetAbroad)
  | founderReturns (facts : FounderAndCompany)
  | separationReturns (facts : SpinReturns)
  | insurerReturns (facts : CaliforniaInsuranceAdjustment)
  | registerTax (facts : CompanyRegisterYear)
  | issuerWithState (facts : JointTaxableIssuer)
  | companyDeposits (facts : IssuerCashYear)
  | acquirerLoss (facts : AcquiredLoss)
  | ownershipBoth (facts : CompanyAfterShift)
  | crossedPurchase (facts : AbsorbedCompany)
  | chargeReturns (facts : ChargeYear)
  | domesticReceipt (facts : DomesticReceiptYear)
  | familyBuyback (facts : CashExitYear)
  | relatedHolder (facts : IntercompanyCashSale)
  | endingAccounts (facts : WindupYear)
  | deemedSaleReturns (facts : PurchaseTaxYear)
  | hybridCharges (facts : HybridTaxYear)
  | linkedTax (facts : StapledTrades)
  | corporationActivity (facts : EventReturn)
  | insurerOnBothBooks (facts : EarningsOfInsurer)
  | productionCredit (facts : ForeignProductionYear)
  | foreignCompanyPair (facts : CombinedBranchBooks)
  | combinedForeignProfit (facts : SingleCFCBusiness)
  | combinedExport (facts : ParentAndDISC)
  | finalInstallment (facts : CompanyPayingTransition)
  | oldStateLoss (facts : PriorDisasterCompany)
  | taxableFire (facts : TaxableBusinessAward)
  | jointStateCarry (facts : LossAndCreditOwner)
  | sourcedGroup (facts : SourcedCompanyYear)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | additionalTaxes (v : Judgments Effect)
  | paidDividends (v : Judgments Effect)
  | deficiencyDividends (v : Judgments Effect)
  | companyBases (v : Judgments Effect)
  | holdingCharacter (v : Judgments Effect)
  | corporateDRD (v : Judgments Effect)
  | companyAllowances (v : Judgments Effect)
  | waterInvestment (v : Judgments Effect)
  | stockEntitlements (v : Judgments Effect)
  | profitsAndPayout (v : Judgments Effect)
  | payoutAdoption (v : Judgments Effect)
  | debtCharacter (v : Judgments Effect)
  | overseasContributions (v : Judgments Effect)
  | foundersExchange (v : Judgments Effect)
  | exchangedBasis (v : Judgments Effect)
  | reorganizationReceipts (v : Judgments Effect)
  | divisionAndAcquisition (v : Judgments Effect)
  | stateInsurer (v : Judgments Effect)
  | holdingsAndGroup (v : Judgments Effect)
  | companyBusinessTests (v : Judgments Effect)
  | companyAnnualFloor (v : Judgments Effect)
  | annualIssuerRates (v : Judgments Effect)
  | issuerClosingCredits (v : Judgments Effect)
  | companyEstimateRefund (v : Judgments Effect)
  | stateCompanyEstimates (v : Judgments Effect)
  | corporateFederalRisk (v : Judgments Effect)
  | companyEstimateRisk (v : Judgments Effect)
  | mergerDefinitions (v : Judgments Effect)
  | predecessorItems (v : Judgments Effect)
  | changesAndLosses (v : Judgments Effect)
  | limitedCreditsAndGains (v : Judgments Effect)
  | companyCharges (v : Judgments Effect)
  | shareholderAttribution (v : Judgments Effect)
  | retentionTax (v : AnnualTax)
  | internationalCompanyTax (v : CrossBorderTax)
  | distributionTax (v : TwoClosingReturns)
  | outboundAssetTax (v : OverseasTaxes)
  | founderReturns (v : TransferTaxes)
  | separationReturns (v : SpunCompany)
  | insurerReturns (v : InsuranceTaxResult)
  | registerTax (v : AnnualTax)
  | issuerWithState (v : PeriodTaxes)
  | companyDeposits (v : PaidIssuer)
  | acquirerLoss (v : InheritedReturn)
  | ownershipBoth (v : AfterShiftReturn)
  | crossedPurchase (v : CrossedReturn)
  | chargeReturns (v : ChargeReturns)
  | domesticReceipt (v : RecipientTax)
  | familyBuyback (v : CashExitReturns)
  | relatedHolder (v : RelatedHolderTaxes)
  | endingAccounts (v : FinalTaxAccounts)
  | deemedSaleReturns (v : TargetYearAmounts)
  | hybridCharges (v : HybridAccounts)
  | linkedTax (v : StapledReturns)
  | corporationActivity (v : ActivityAssessment)
  | insurerOnBothBooks (v : InsuranceDeductionTotals)
  | productionCredit (v : ProductionTaxes)
  | foreignCompanyPair (v : TwoBranchTaxes)
  | combinedForeignProfit (v : CorporationWithOneCFC)
  | combinedExport (v : ExportGroupLiability)
  | finalInstallment (v : CorporateTransitionDue)
  | oldStateLoss (v : CompanyTaxes)
  | taxableFire (v : BusinessAwardTaxes)
  | jointStateCarry (v : CarryAndPayment)
  | sourcedGroup (v : CompanyTaxes)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .additionalTaxes x => ByText.fromRule .additionalTaxes
      (ReturnsAndCollectionLaw.resolve (additionalTaxesRule c.label) x) _ (additionalTaxes_cases c.label x)
  | .paidDividends x => ByText.fromRule .paidDividends
      (ReturnsAndCollectionLaw.resolve (paidDividendsRule c.label) x) _ (paidDividends_cases c.label x)
  | .deficiencyDividends x => ByText.fromRule .deficiencyDividends
      (ReturnsAndCollectionLaw.resolve (deficiencyDividendsRule c.label) x) _ (deficiencyDividends_cases c.label x)
  | .companyBases x => ByText.fromRule .companyBases
      (ReturnsAndCollectionLaw.resolve (companyBasesRule c.label) x) _ (companyBases_cases c.label x)
  | .holdingCharacter x => ByText.fromRule .holdingCharacter
      (ReturnsAndCollectionLaw.resolve (holdingCharacterRule c.label) x) _ (holdingCharacter_cases c.label x)
  | .corporateDRD x => ByText.fromRule .corporateDRD
      (ReturnsAndCollectionLaw.resolve (corporateDRDRule c.label) x) _ (corporateDRD_cases c.label x)
  | .companyAllowances x => ByText.fromRule .companyAllowances
      (ReturnsAndCollectionLaw.resolve (companyAllowancesRule c.label) x) _ (companyAllowances_cases c.label x)
  | .waterInvestment x => ByText.fromRule .waterInvestment
      (ReturnsAndCollectionLaw.resolve (waterInvestmentRule c.label) x) _ (waterInvestment_cases c.label x)
  | .stockEntitlements x => ByText.fromRule .stockEntitlements
      (ReturnsAndCollectionLaw.resolve (stockEntitlementsRule c.label) x) _ (stockEntitlements_cases c.label x)
  | .profitsAndPayout x => ByText.fromRule .profitsAndPayout
      (ReturnsAndCollectionLaw.resolve (profitsAndPayoutRule c.label) x) _ (profitsAndPayout_cases c.label x)
  | .payoutAdoption x => ByText.fromRule .payoutAdoption
      (ReturnsAndCollectionLaw.resolve (payoutAdoptionRule c.label) x) _ (payoutAdoption_cases c.label x)
  | .debtCharacter x => ByText.fromRule .debtCharacter
      (ReturnsAndCollectionLaw.resolve (debtCharacterRule c.label) x) _ (debtCharacter_cases c.label x)
  | .overseasContributions x => ByText.fromRule .overseasContributions
      (ReturnsAndCollectionLaw.resolve (overseasContributionsRule c.label) x) _ (overseasContributions_cases c.label x)
  | .foundersExchange x => ByText.fromRule .foundersExchange
      (ReturnsAndCollectionLaw.resolve (foundersExchangeRule c.label) x) _ (foundersExchange_cases c.label x)
  | .exchangedBasis x => ByText.fromRule .exchangedBasis
      (ReturnsAndCollectionLaw.resolve (exchangedBasisRule c.label) x) _ (exchangedBasis_cases c.label x)
  | .reorganizationReceipts x => ByText.fromRule .reorganizationReceipts
      (ReturnsAndCollectionLaw.resolve (reorganizationReceiptsRule c.label) x) _ (reorganizationReceipts_cases c.label x)
  | .divisionAndAcquisition x => ByText.fromRule .divisionAndAcquisition
      (ReturnsAndCollectionLaw.resolve (divisionAndAcquisitionRule c.label) x) _ (divisionAndAcquisition_cases c.label x)
  | .stateInsurer x => ByText.fromRule .stateInsurer
      (ReturnsAndCollectionLaw.resolve (stateInsurerRule c.label) x) _ (stateInsurer_cases c.label x)
  | .holdingsAndGroup x => ByText.fromRule .holdingsAndGroup
      (ReturnsAndCollectionLaw.resolve (holdingsAndGroupRule c.label) x) _ (holdingsAndGroup_cases c.label x)
  | .companyBusinessTests x => ByText.fromRule .companyBusinessTests
      (ReturnsAndCollectionLaw.resolve (companyBusinessTestsRule c.label) x) _ (companyBusinessTests_cases c.label x)
  | .companyAnnualFloor x => ByText.fromRule .companyAnnualFloor
      (ReturnsAndCollectionLaw.resolve (companyAnnualFloorRule c.label) x) _ (companyAnnualFloor_cases c.label x)
  | .annualIssuerRates x => ByText.fromRule .annualIssuerRates
      (ReturnsAndCollectionLaw.resolve (annualIssuerRatesRule c.label) x) _ (annualIssuerRates_cases c.label x)
  | .issuerClosingCredits x => ByText.fromRule .issuerClosingCredits
      (ReturnsAndCollectionLaw.resolve (issuerClosingCreditsRule c.label) x) _ (issuerClosingCredits_cases c.label x)
  | .companyEstimateRefund x => ByText.fromRule .companyEstimateRefund
      (ReturnsAndCollectionLaw.resolve (companyEstimateRefundRule c.label) x) _ (companyEstimateRefund_cases c.label x)
  | .stateCompanyEstimates x => ByText.fromRule .stateCompanyEstimates
      (ReturnsAndCollectionLaw.resolve (stateCompanyEstimatesRule c.label) x) _ (stateCompanyEstimates_cases c.label x)
  | .corporateFederalRisk x => ByText.fromRule .corporateFederalRisk
      (ReturnsAndCollectionLaw.resolve (corporateFederalRiskRule c.label) x) _ (corporateFederalRisk_cases c.label x)
  | .companyEstimateRisk x => ByText.fromRule .companyEstimateRisk
      (ReturnsAndCollectionLaw.resolve (companyEstimateRiskRule c.label) x) _ (companyEstimateRisk_cases c.label x)
  | .mergerDefinitions x => ByText.fromRule .mergerDefinitions
      (ReturnsAndCollectionLaw.resolve (mergerDefinitionsRule c.label) x) _ (mergerDefinitions_cases c.label x)
  | .predecessorItems x => ByText.fromRule .predecessorItems
      (ReturnsAndCollectionLaw.resolve (predecessorItemsRule c.label) x) _ (predecessorItems_cases c.label x)
  | .changesAndLosses x => ByText.fromRule .changesAndLosses
      (ReturnsAndCollectionLaw.resolve (changesAndLossesRule c.label) x) _ (changesAndLosses_cases c.label x)
  | .limitedCreditsAndGains x => ByText.fromRule .limitedCreditsAndGains
      (ReturnsAndCollectionLaw.resolve (limitedCreditsAndGainsRule c.label) x) _ (limitedCreditsAndGains_cases c.label x)
  | .companyCharges x => ByText.fromRule .companyCharges
      (ReturnsAndCollectionLaw.resolve (companyChargesRule c.label) x) _ (companyCharges_cases c.label x)
  | .shareholderAttribution x => ByText.fromRule .shareholderAttribution
      (ReturnsAndCollectionLaw.resolve (shareholderAttributionRule c.label) x) _ (shareholderAttribution_cases c.label x)
  | .retentionTax x => ByText.fromRule .retentionTax
      (ReturnsAndCollectionLaw.resolve (twoTaxRule c.label) x) _ (twoTax_cases c.label x)
  | .internationalCompanyTax x => ByText.fromRule .internationalCompanyTax
      (ReturnsAndCollectionLaw.resolve (exportTaxRule c.label) x) _ (exportTax_cases c.label x)
  | .distributionTax x => ByText.fromRule .distributionTax
      (ReturnsAndCollectionLaw.resolve (closingTaxRule c.label) x) _ (closingTax_cases c.label x)
  | .outboundAssetTax x => ByText.fromRule .outboundAssetTax
      (ReturnsAndCollectionLaw.resolve (outboundTaxRule c.label) x) _ (outboundTax_cases c.label x)
  | .founderReturns x => ByText.fromRule .founderReturns
      (ReturnsAndCollectionLaw.resolve (formationTaxRule c.label) x) _ (formationTax_cases c.label x)
  | .separationReturns x => ByText.fromRule .separationReturns
      (ReturnsAndCollectionLaw.resolve (spinAndTaxRule c.label) x) _ (spinAndTax_cases c.label x)
  | .insurerReturns x => ByText.fromRule .insurerReturns
      (ReturnsAndCollectionLaw.resolve (insurerCompanyRule c.label) x) _ (insurerCompany_cases c.label x)
  | .registerTax x => ByText.fromRule .registerTax
      (ReturnsAndCollectionLaw.resolve (closeTaxRule c.label) x) _ (closeTax_cases c.label x)
  | .issuerWithState x => ByText.fromRule .issuerWithState
      (ReturnsAndCollectionLaw.resolve (issuerWithStateRule c.label) x) _ (issuerWithState_cases c.label x)
  | .companyDeposits x => ByText.fromRule .companyDeposits
      (ReturnsAndCollectionLaw.resolve (combinedDepositsRule c.label) x) _ (combinedDeposits_cases c.label x)
  | .acquirerLoss x => ByText.fromRule .acquirerLoss
      (ReturnsAndCollectionLaw.resolve (acquirerLossRule c.label) x) _ (acquirerLoss_cases c.label x)
  | .ownershipBoth x => ByText.fromRule .ownershipBoth
      (ReturnsAndCollectionLaw.resolve (ownershipBothRule c.label) x) _ (ownershipBoth_cases c.label x)
  | .crossedPurchase x => ByText.fromRule .crossedPurchase
      (ReturnsAndCollectionLaw.resolve (protectedSalesRule c.label) x) _ (protectedSales_cases c.label x)
  | .chargeReturns x => ByText.fromRule .chargeReturns
      (ReturnsAndCollectionLaw.resolve (chargeReturnsRule c.label) x) _ (chargeReturns_cases c.label x)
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
  | .corporationActivity x => ByText.fromRule .corporationActivity
      (ReturnsAndCollectionLaw.resolve (corporationActivityRule c.label) x) _ (corporationActivity_cases c.label x)
  | .insurerOnBothBooks x => ByText.fromRule .insurerOnBothBooks
      (ReturnsAndCollectionLaw.resolve (insurerOnBothBooksRule c.label) x) _ (insurerOnBothBooks_cases c.label x)
  | .productionCredit x => ByText.fromRule .productionCredit
      (ReturnsAndCollectionLaw.resolve (productionCreditRule c.label) x) _ (productionCredit_cases c.label x)
  | .foreignCompanyPair x => ByText.fromRule .foreignCompanyPair
      (ReturnsAndCollectionLaw.resolve (foreignCompanyPairRule c.label) x) _ (foreignCompanyPair_cases c.label x)
  | .combinedForeignProfit x => ByText.fromRule .combinedForeignProfit
      (ReturnsAndCollectionLaw.resolve (combinedForeignProfitRule c.label) x) _ (combinedForeignProfit_cases c.label x)
  | .combinedExport x => ByText.fromRule .combinedExport
      (ReturnsAndCollectionLaw.resolve (combinedExportRule c.label) x) _ (combinedExport_cases c.label x)
  | .finalInstallment x => ByText.fromRule .finalInstallment
      (ReturnsAndCollectionLaw.resolve (finalInstallmentRule c.label) x) _ (finalInstallment_cases c.label x)
  | .oldStateLoss x => ByText.fromRule .oldStateLoss
      (ReturnsAndCollectionLaw.resolve (oldStateLossRule c.label) x) _ (oldStateLoss_cases c.label x)
  | .taxableFire x => ByText.fromRule .taxableFire
      (ReturnsAndCollectionLaw.resolve (taxableFireRule c.label) x) _ (taxableFire_cases c.label x)
  | .jointStateCarry x => ByText.fromRule .jointStateCarry
      (ReturnsAndCollectionLaw.resolve (jointStateCarryRule c.label) x) _ (jointStateCarry_cases c.label x)
  | .sourcedGroup x => ByText.fromRule .sourcedGroup
      (ReturnsAndCollectionLaw.resolve (sourcedGroupRule c.label) x) _ (sourcedGroup_cases c.label x)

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
end TaxLaw.CorporateEarningsLaw

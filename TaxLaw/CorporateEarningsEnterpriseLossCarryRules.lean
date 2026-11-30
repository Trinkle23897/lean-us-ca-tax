import TaxLaw.AccountingPeriodContracts
import TaxLaw.CarryAndElectionInOneYear
import TaxLaw.CompanyAMTCalifornia
import TaxLaw.CompanyPowersAndDiscontinuance
import TaxLaw.CompensationForBothReturns
import TaxLaw.CorporateEarningsEnterpriseLossCarryTexts
import TaxLaw.CorporateYearWithConsent
import TaxLaw.DomesticRecipientReturns
import TaxLaw.ForeignIncomeBothReturns
import TaxLaw.HybridPaymentAccounts
import TaxLaw.InsurerOnBothBooks
import TaxLaw.InterestThroughFundShares
import TaxLaw.LargeSalesInBothLedgers
import TaxLaw.LiquidationYearAccounts
import TaxLaw.RealtyLossWaterfall
import TaxLaw.RecognizingReceiptsInCalifornia
import TaxLaw.RelatedPurchaseReturns
import TaxLaw.ScopeOfTheFranchiseTax
import TaxLaw.StateEventsOnTwoReturns
import TaxLaw.StateInvestmentBasisContracts
import TaxLaw.StateNetOperatingLosses
import TaxLaw.StateSubSPlans
import TaxLaw.StockDividendsAndPlanDeduction
import TaxLaw.TargetWithDeemedSale
import TaxLaw.TrustPayoutLedgers
import TaxLaw.WaterEdgeAndTestedProfit
import TaxLaw.YearOfCompanyPayments
import TaxLaw.YearOfStapledReturns
namespace TaxLaw.CorporateEarningsEnterpriseLossCarryLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enterpriseLossCarry (facts : NOLAcrossYears)
  | firmMeaning (facts : CorporateDefinitions)
  | returnAndPowers (facts : PowersOrRail)
  | minimumReturnsCA (facts : MinimumReturns)
  | sStateTaxes (facts : WhichSAccount)
  | deferredStateMethods (facts : StateAccountChange)
  | stateIncomePeriods (facts : TermAndAcceleration)
  | taxableCaliforniaAssets (facts : StateInvestmentEvent)
  | combinedForeignProfit (facts : SingleCFCBusiness)
  | jointStateCarry (facts : LossAndCreditOwner)
  | stockPlanDeductions (facts : DeductionYear)
  | bothInstallments (facts : SaleInTwoBooks)
  | rentalLossLaws (facts : RentalLossInput)
  | municipalFundBoth (facts : InterestDividendBooks)
  | inventoryTaxBoth (facts : TrustLedgers)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enterpriseLossCarry (v : Judgments Effect)
  | firmMeaning (v : Judgments Effect)
  | returnAndPowers (v : Judgments Effect)
  | minimumReturnsCA (v : Judgments Effect)
  | sStateTaxes (v : Judgments Effect)
  | deferredStateMethods (v : Judgments Effect)
  | stateIncomePeriods (v : Judgments Effect)
  | taxableCaliforniaAssets (v : Judgments Effect)
  | combinedForeignProfit (v : CorporationWithOneCFC)
  | jointStateCarry (v : CarryAndPayment)
  | stockPlanDeductions (v : EmployeeStockDeductions)
  | bothInstallments (v : InstallmentReports)
  | rentalLossLaws (v : SplitRealtyLoss)
  | municipalFundBoth (v : TaxedFundAndInterest)
  | inventoryTaxBoth (v : TrustTaxPair)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enterpriseLossCarry x => ByText.fromRule .enterpriseLossCarry
      (ReturnsAndCollectionLaw.resolve (enterpriseLossCarryRule c.label) x) _ (enterpriseLossCarry_cases c.label x)
  | .firmMeaning x => ByText.fromRule .firmMeaning
      (ReturnsAndCollectionLaw.resolve (firmMeaningRule c.label) x) _ (firmMeaning_cases c.label x)
  | .returnAndPowers x => ByText.fromRule .returnAndPowers
      (ReturnsAndCollectionLaw.resolve (returnAndPowersRule c.label) x) _ (returnAndPowers_cases c.label x)
  | .minimumReturnsCA x => ByText.fromRule .minimumReturnsCA
      (ReturnsAndCollectionLaw.resolve (minimumReturnsCARule c.label) x) _ (minimumReturnsCA_cases c.label x)
  | .sStateTaxes x => ByText.fromRule .sStateTaxes
      (ReturnsAndCollectionLaw.resolve (sStateTaxesRule c.label) x) _ (sStateTaxes_cases c.label x)
  | .deferredStateMethods x => ByText.fromRule .deferredStateMethods
      (ReturnsAndCollectionLaw.resolve (deferredStateMethodsRule c.label) x) _ (deferredStateMethods_cases c.label x)
  | .stateIncomePeriods x => ByText.fromRule .stateIncomePeriods
      (ReturnsAndCollectionLaw.resolve (stateIncomePeriodsRule c.label) x) _ (stateIncomePeriods_cases c.label x)
  | .taxableCaliforniaAssets x => ByText.fromRule .taxableCaliforniaAssets
      (ReturnsAndCollectionLaw.resolve (taxableCaliforniaAssetsRule c.label) x) _ (taxableCaliforniaAssets_cases c.label x)
  | .combinedForeignProfit x => ByText.fromRule .combinedForeignProfit
      (ReturnsAndCollectionLaw.resolve (combinedForeignProfitRule c.label) x) _ (combinedForeignProfit_cases c.label x)
  | .jointStateCarry x => ByText.fromRule .jointStateCarry
      (ReturnsAndCollectionLaw.resolve (jointStateCarryRule c.label) x) _ (jointStateCarry_cases c.label x)
  | .stockPlanDeductions x => ByText.fromRule .stockPlanDeductions
      (ReturnsAndCollectionLaw.resolve (stockPlanDeductionsRule c.label) x) _ (stockPlanDeductions_cases c.label x)
  | .bothInstallments x => ByText.fromRule .bothInstallments
      (ReturnsAndCollectionLaw.resolve (bothInstallmentsRule c.label) x) _ (bothInstallments_cases c.label x)
  | .rentalLossLaws x => ByText.fromRule .rentalLossLaws
      (ReturnsAndCollectionLaw.resolve (rentalLossLawsRule c.label) x) _ (rentalLossLaws_cases c.label x)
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
end TaxLaw.CorporateEarningsEnterpriseLossCarryLaw

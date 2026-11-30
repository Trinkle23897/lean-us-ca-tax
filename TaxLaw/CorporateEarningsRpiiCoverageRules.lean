import TaxLaw.BusinessCreditLimitsCalifornia
import TaxLaw.CarryAndElectionInOneYear
import TaxLaw.ClassifyingForeignCompanyIncome
import TaxLaw.CompensationForBothReturns
import TaxLaw.ConnectedPolicies
import TaxLaw.CorporateEarningsRpiiCoverageTexts
import TaxLaw.CorporateYearWithConsent
import TaxLaw.DisasterBalances2025
import TaxLaw.DomesticRecipientReturns
import TaxLaw.EarlierIncomeBothReturns
import TaxLaw.ExporterDividends
import TaxLaw.FirmReceiptsCalifornia
import TaxLaw.ForeignIncomeBothReturns
import TaxLaw.ForeignMoneyAndRequests
import TaxLaw.GoldenStateAccounts
import TaxLaw.GrantPlansCalifornia
import TaxLaw.HybridPaymentAccounts
import TaxLaw.InsurerOnBothBooks
import TaxLaw.LiquidationYearAccounts
import TaxLaw.RelatedPurchaseReturns
import TaxLaw.SalesForDomesticExports
import TaxLaw.SettlementsCalifornia
import TaxLaw.StateEventsOnTwoReturns
import TaxLaw.SubpartFTransition
import TaxLaw.TargetWithDeemedSale
import TaxLaw.YearOfCompanyPayments
import TaxLaw.YearOfStapledReturns
namespace TaxLaw.CorporateEarningsRpiiCoverageLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | rpiiCoverage (facts : InsuredPersonsAbroad)
  | baseCompanies (facts : ForeignTransactions)
  | foreignMoney (facts : InternationalAccountFacts)
  | exportSaleMethods (facts : DomesticExportTests)
  | discDistributions (facts : StockOfExporter)
  | historicForeignTransition (facts : TransitionInquiry)
  | carryLocalDisaster (facts : CountyDamage)
  | environmentalAwards (facts : VictimProtection)
  | stateGrantSchedules (facts : GrantsAndUtilityBills)
  | enterpriseGrossSources (facts : CaliforniaCompanyInclusions)
  | schoolPlanStates (facts : EducationPlanStatus)
  | businessCreditTurns (facts : CapOrElection)
  | priorIncome (facts : SoleForeignInvestor)
  | combinedForeignProfit (facts : SingleCFCBusiness)
  | combinedExport (facts : ParentAndDISC)
  | finalInstallment (facts : CompanyPayingTransition)
  | oldStateLoss (facts : PriorDisasterCompany)
  | taxableFire (facts : TaxableBusinessAward)
  | jointStateCarry (facts : LossAndCreditOwner)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | rpiiCoverage (v : Judgments Effect)
  | baseCompanies (v : Judgments Effect)
  | foreignMoney (v : Judgments Effect)
  | exportSaleMethods (v : Judgments Effect)
  | discDistributions (v : Judgments Effect)
  | historicForeignTransition (v : Judgments Effect)
  | carryLocalDisaster (v : Judgments Effect)
  | environmentalAwards (v : Judgments Effect)
  | stateGrantSchedules (v : Judgments Effect)
  | enterpriseGrossSources (v : Judgments Effect)
  | schoolPlanStates (v : Judgments Effect)
  | businessCreditTurns (v : Judgments Effect)
  | priorIncome (v : PriorIncomeReturn)
  | combinedForeignProfit (v : CorporationWithOneCFC)
  | combinedExport (v : ExportGroupLiability)
  | finalInstallment (v : CorporateTransitionDue)
  | oldStateLoss (v : CompanyTaxes)
  | taxableFire (v : BusinessAwardTaxes)
  | jointStateCarry (v : CarryAndPayment)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .rpiiCoverage x => ByText.fromRule .rpiiCoverage
      (ReturnsAndCollectionLaw.resolve (rpiiCoverageRule c.label) x) _ (rpiiCoverage_cases c.label x)
  | .baseCompanies x => ByText.fromRule .baseCompanies
      (ReturnsAndCollectionLaw.resolve (baseCompaniesRule c.label) x) _ (baseCompanies_cases c.label x)
  | .foreignMoney x => ByText.fromRule .foreignMoney
      (ReturnsAndCollectionLaw.resolve (foreignMoneyRule c.label) x) _ (foreignMoney_cases c.label x)
  | .exportSaleMethods x => ByText.fromRule .exportSaleMethods
      (ReturnsAndCollectionLaw.resolve (exportSaleMethodsRule c.label) x) _ (exportSaleMethods_cases c.label x)
  | .discDistributions x => ByText.fromRule .discDistributions
      (ReturnsAndCollectionLaw.resolve (discDistributionsRule c.label) x) _ (discDistributions_cases c.label x)
  | .historicForeignTransition x => ByText.fromRule .historicForeignTransition
      (ReturnsAndCollectionLaw.resolve (historicForeignTransitionRule c.label) x) _ (historicForeignTransition_cases c.label x)
  | .carryLocalDisaster x => ByText.fromRule .carryLocalDisaster
      (ReturnsAndCollectionLaw.resolve (carryLocalDisasterRule c.label) x) _ (carryLocalDisaster_cases c.label x)
  | .environmentalAwards x => ByText.fromRule .environmentalAwards
      (ReturnsAndCollectionLaw.resolve (environmentalAwardsRule c.label) x) _ (environmentalAwards_cases c.label x)
  | .stateGrantSchedules x => ByText.fromRule .stateGrantSchedules
      (ReturnsAndCollectionLaw.resolve (stateGrantSchedulesRule c.label) x) _ (stateGrantSchedules_cases c.label x)
  | .enterpriseGrossSources x => ByText.fromRule .enterpriseGrossSources
      (ReturnsAndCollectionLaw.resolve (enterpriseGrossSourcesRule c.label) x) _ (enterpriseGrossSources_cases c.label x)
  | .schoolPlanStates x => ByText.fromRule .schoolPlanStates
      (ReturnsAndCollectionLaw.resolve (schoolPlanStatesRule c.label) x) _ (schoolPlanStates_cases c.label x)
  | .businessCreditTurns x => ByText.fromRule .businessCreditTurns
      (ReturnsAndCollectionLaw.resolve (businessCreditTurnsRule c.label) x) _ (businessCreditTurns_cases c.label x)
  | .priorIncome x => ByText.fromRule .priorIncome
      (ReturnsAndCollectionLaw.resolve (priorIncomeRule c.label) x) _ (priorIncome_cases c.label x)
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
end TaxLaw.CorporateEarningsRpiiCoverageLaw

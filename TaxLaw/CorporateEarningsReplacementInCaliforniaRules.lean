import TaxLaw.BothCompanyRestrictions
import TaxLaw.BusinessAndInvestmentAssignment
import TaxLaw.CaliforniaBarredItems
import TaxLaw.CompensationForBothReturns
import TaxLaw.CorporateEarningsReplacementInCaliforniaTexts
import TaxLaw.CorporateYearWithConsent
import TaxLaw.DomesticRecipientReturns
import TaxLaw.ExporterGroupReturn
import TaxLaw.ForeignIncomeBothReturns
import TaxLaw.HybridPaymentAccounts
import TaxLaw.InsurerOnBothBooks
import TaxLaw.LiquidationYearAccounts
import TaxLaw.LocalOutlayChoices
import TaxLaw.PropertyChangeContracts
import TaxLaw.RelatedPurchaseReturns
import TaxLaw.ReportingAtUSBorder
import TaxLaw.StateCorporateGiftPlans
import TaxLaw.StateDepreciationPlans
import TaxLaw.StateEventsOnTwoReturns
import TaxLaw.StateOperatingExpensePlans
import TaxLaw.TargetWithDeemedSale
import TaxLaw.WaterEdgeAndTestedProfit
import TaxLaw.YearOfCompanyPayments
import TaxLaw.YearOfStapledReturns
namespace TaxLaw.CorporateEarningsReplacementInCaliforniaLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | replacementInCalifornia (facts : WhichLocalTransfer)
  | stateExpenseClaims (facts : EmployerChargeQuestion)
  | stateDepreciation (facts : StateExpenseAsset)
  | corporateGivingEvents (facts : CorporateGivingEvent)
  | corporateOutlayChoices (facts : LocalOutlayChoice)
  | companyDisallowance (facts : CompanyDisallowance)
  | stateDisallowedItems (facts : CostsUnderStateRestrictions)
  | whereGroupIncomeGoes (facts : CaliforniaPartition)
  | foreignCombinedReport (facts : WaterBoundary)
  | combinedForeignProfit (facts : SingleCFCBusiness)
  | combinedExport (facts : ParentAndDISC)
  | sourcedGroup (facts : SourcedCompanyYear)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | replacementInCalifornia (v : Judgments Effect)
  | stateExpenseClaims (v : Judgments Effect)
  | stateDepreciation (v : Judgments Effect)
  | corporateGivingEvents (v : Judgments Effect)
  | corporateOutlayChoices (v : Judgments Effect)
  | companyDisallowance (v : Judgments Effect)
  | stateDisallowedItems (v : Judgments Effect)
  | whereGroupIncomeGoes (v : Judgments Effect)
  | foreignCombinedReport (v : Judgments Effect)
  | combinedForeignProfit (v : CorporationWithOneCFC)
  | combinedExport (v : ExportGroupLiability)
  | sourcedGroup (v : CompanyTaxes)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .replacementInCalifornia x => ByText.fromRule .replacementInCalifornia
      (ReturnsAndCollectionLaw.resolve (replacementInCaliforniaRule c.label) x) _ (replacementInCalifornia_cases c.label x)
  | .stateExpenseClaims x => ByText.fromRule .stateExpenseClaims
      (ReturnsAndCollectionLaw.resolve (stateExpenseClaimsRule c.label) x) _ (stateExpenseClaims_cases c.label x)
  | .stateDepreciation x => ByText.fromRule .stateDepreciation
      (ReturnsAndCollectionLaw.resolve (stateDepreciationRule c.label) x) _ (stateDepreciation_cases c.label x)
  | .corporateGivingEvents x => ByText.fromRule .corporateGivingEvents
      (ReturnsAndCollectionLaw.resolve (corporateGivingEventsRule c.label) x) _ (corporateGivingEvents_cases c.label x)
  | .corporateOutlayChoices x => ByText.fromRule .corporateOutlayChoices
      (ReturnsAndCollectionLaw.resolve (corporateOutlayChoicesRule c.label) x) _ (corporateOutlayChoices_cases c.label x)
  | .companyDisallowance x => ByText.fromRule .companyDisallowance
      (ReturnsAndCollectionLaw.resolve (companyDisallowanceRule c.label) x) _ (companyDisallowance_cases c.label x)
  | .stateDisallowedItems x => ByText.fromRule .stateDisallowedItems
      (ReturnsAndCollectionLaw.resolve (stateDisallowedItemsRule c.label) x) _ (stateDisallowedItems_cases c.label x)
  | .whereGroupIncomeGoes x => ByText.fromRule .whereGroupIncomeGoes
      (ReturnsAndCollectionLaw.resolve (whereGroupIncomeGoesRule c.label) x) _ (whereGroupIncomeGoes_cases c.label x)
  | .foreignCombinedReport x => ByText.fromRule .foreignCombinedReport
      (ReturnsAndCollectionLaw.resolve (foreignCombinedReportRule c.label) x) _ (foreignCombinedReport_cases c.label x)
  | .combinedForeignProfit x => ByText.fromRule .combinedForeignProfit
      (ReturnsAndCollectionLaw.resolve (combinedForeignProfitRule c.label) x) _ (combinedForeignProfit_cases c.label x)
  | .combinedExport x => ByText.fromRule .combinedExport
      (ReturnsAndCollectionLaw.resolve (combinedExportRule c.label) x) _ (combinedExport_cases c.label x)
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
end TaxLaw.CorporateEarningsReplacementInCaliforniaLaw

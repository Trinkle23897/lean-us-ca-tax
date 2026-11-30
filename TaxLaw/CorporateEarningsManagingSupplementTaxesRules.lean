import TaxLaw.AllocatingCountyRevenueLetters
import TaxLaw.CompensationForBothReturns
import TaxLaw.CorporateEarningsManagingSupplementTaxesTexts
import TaxLaw.CorporateYearWithConsent
import TaxLaw.CountyBindingAwardsLetters
import TaxLaw.DistrictShiftIntoEducationLetters
import TaxLaw.DomesticRecipientReturns
import TaxLaw.EducationShiftAndRestoration
import TaxLaw.ForeignIncomeBothReturns
import TaxLaw.HybridPaymentAccounts
import TaxLaw.InsurerOnBothBooks
import TaxLaw.LiquidationYearAccounts
import TaxLaw.LocalAuthorityExceptionLetters
import TaxLaw.LocalEducationExceptionsLetters
import TaxLaw.LocalValuationStaffLetters
import TaxLaw.MunicipalTaxEquityLetters
import TaxLaw.PropertyInLieuRevenueLetters
import TaxLaw.RelatedPurchaseReturns
import TaxLaw.StateEventsOnTwoReturns
import TaxLaw.SupplementCollectionAndShareLetters
import TaxLaw.TargetWithDeemedSale
import TaxLaw.TaxBoundaryExchangeLetters
import TaxLaw.YearOfCompanyPayments
import TaxLaw.YearOfStapledReturns
namespace TaxLaw.CorporateEarningsManagingSupplementTaxesLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | managingSupplementTaxes (facts : SupplementCollectionAndShareQuery)
  | agencyGrowthAndReceipts (facts : AllocatingCountyRevenueQuery)
  | shiftedDistrictRevenue (facts : LocalAuthorityExceptionQuery)
  | adminAssessorFinancing (facts : CountyBindingAwardsQuery)
  | stateCountyAssessorSupport (facts : LocalValuationStaffQuery)
  | schoolInitialEraShift (facts : EducationShiftAndRestorationQuery)
  | agencyAndEducationOffsets (facts : LocalEducationExceptionsQuery)
  | exchangesSalesVehicle (facts : PropertyInLieuRevenueQuery)
  | alternativeLocalCuts (facts : DistrictShiftIntoEducationQuery)
  | agencyEquityShare (facts : MunicipalTaxEquityQuery)
  | areaResolutionExchange (facts : TaxBoundaryExchangeQuery)
  | countyBothRolls (facts : CountyCashExample)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | managingSupplementTaxes (v : Judgments Effect)
  | agencyGrowthAndReceipts (v : Judgments Effect)
  | shiftedDistrictRevenue (v : Judgments Effect)
  | adminAssessorFinancing (v : Judgments Effect)
  | stateCountyAssessorSupport (v : Judgments Effect)
  | schoolInitialEraShift (v : Judgments Effect)
  | agencyAndEducationOffsets (v : Judgments Effect)
  | exchangesSalesVehicle (v : Judgments Effect)
  | alternativeLocalCuts (v : Judgments Effect)
  | agencyEquityShare (v : Judgments Effect)
  | areaResolutionExchange (v : Judgments Effect)
  | countyBothRolls (v : ReceiptsAcrossRolls)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .managingSupplementTaxes x => ByText.fromRule .managingSupplementTaxes
      (ReturnsAndCollectionLaw.resolve (managingSupplementTaxesRule c.label) x) _ (managingSupplementTaxes_cases c.label x)
  | .agencyGrowthAndReceipts x => ByText.fromRule .agencyGrowthAndReceipts
      (ReturnsAndCollectionLaw.resolve (agencyGrowthAndReceiptsRule c.label) x) _ (agencyGrowthAndReceipts_cases c.label x)
  | .shiftedDistrictRevenue x => ByText.fromRule .shiftedDistrictRevenue
      (ReturnsAndCollectionLaw.resolve (shiftedDistrictRevenueRule c.label) x) _ (shiftedDistrictRevenue_cases c.label x)
  | .adminAssessorFinancing x => ByText.fromRule .adminAssessorFinancing
      (ReturnsAndCollectionLaw.resolve (adminAssessorFinancingRule c.label) x) _ (adminAssessorFinancing_cases c.label x)
  | .stateCountyAssessorSupport x => ByText.fromRule .stateCountyAssessorSupport
      (ReturnsAndCollectionLaw.resolve (stateCountyAssessorSupportRule c.label) x) _ (stateCountyAssessorSupport_cases c.label x)
  | .schoolInitialEraShift x => ByText.fromRule .schoolInitialEraShift
      (ReturnsAndCollectionLaw.resolve (schoolInitialEraShiftRule c.label) x) _ (schoolInitialEraShift_cases c.label x)
  | .agencyAndEducationOffsets x => ByText.fromRule .agencyAndEducationOffsets
      (ReturnsAndCollectionLaw.resolve (agencyAndEducationOffsetsRule c.label) x) _ (agencyAndEducationOffsets_cases c.label x)
  | .exchangesSalesVehicle x => ByText.fromRule .exchangesSalesVehicle
      (ReturnsAndCollectionLaw.resolve (exchangesSalesVehicleRule c.label) x) _ (exchangesSalesVehicle_cases c.label x)
  | .alternativeLocalCuts x => ByText.fromRule .alternativeLocalCuts
      (ReturnsAndCollectionLaw.resolve (alternativeLocalCutsRule c.label) x) _ (alternativeLocalCuts_cases c.label x)
  | .agencyEquityShare x => ByText.fromRule .agencyEquityShare
      (ReturnsAndCollectionLaw.resolve (agencyEquityShareRule c.label) x) _ (agencyEquityShare_cases c.label x)
  | .areaResolutionExchange x => ByText.fromRule .areaResolutionExchange
      (ReturnsAndCollectionLaw.resolve (areaResolutionExchangeRule c.label) x) _ (areaResolutionExchange_cases c.label x)
  | .countyBothRolls x => ByText.fromRule .countyBothRolls
      (ReturnsAndCollectionLaw.resolve (countyBothRollsRule c.label) x) _ (countyBothRolls_cases c.label x)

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
end TaxLaw.CorporateEarningsManagingSupplementTaxesLaw

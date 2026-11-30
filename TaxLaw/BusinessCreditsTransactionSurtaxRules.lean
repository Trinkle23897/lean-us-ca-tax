import TaxLaw.AlcoholThresholdDates
import TaxLaw.BeveragePlantControls
import TaxLaw.BusinessCreditsTransactionSurtaxTexts
import TaxLaw.CellarTransferLevies
import TaxLaw.DealerDocumentsAndSize
import TaxLaw.DomesticAndImportedSuperfund
import TaxLaw.ExciseExportClaims
import TaxLaw.FederalServiceCharges
import TaxLaw.GoodsByMaker
import TaxLaw.IndustrialAndSpecialUse
import TaxLaw.MakerPriceTiming
import TaxLaw.OzoneLevyAccounts
import TaxLaw.PetroleumTrustLevies
import TaxLaw.SiteAndBondAuthority
import TaxLaw.TerminalFuelAccounts
namespace TaxLaw.BusinessCreditsTransactionSurtaxLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | transactionSurtax (facts : FederalServiceQuestion)
  | assuredSales (facts : SupplyQuestion)
  | makerTiming (facts : ManufacturerPriceQuestion)
  | articleTax (facts : ManufacturedQuestion)
  | routeCharges (facts : FuelConsumerQuestion)
  | fuelLicense (facts : TraderFuelQuestion)
  | terminalFuel (facts : RackQuestion)
  | petroleumFund (facts : PetroleumQuestion)
  | superfundDuty (facts : SuperfundQuestion)
  | ozoneExcises (facts : OzoneQuestion)
  | beverageRates (facts : BeverageRatesQuestion)
  | bondedSpirits (facts : BondedSpiritsQuestion)
  | alcoholSchedule (facts : AlcoholScheduleQuestion)
  | beverageRecovery (facts : BeverageRecoveryQuestion)
  | cellarRecoveries (facts : CellarRecoveriesQuestion)
  | plantLicense (facts : PlantLicenseQuestion)
  | dealerRecords (facts : DealerRecordsQuestion)
  | plantControls (facts : PlantControlsQuestion)
  | industrialExcise (facts : IndustrialExciseQuestion)
  | transactionSurtaxCalc (facts : FederalInvoice)
  | assuredSalesCalc (facts : SaleEvidence)
  | makerTimingCalc (facts : MakerEvent)
  | articleTaxCalc (facts : ManufacturerLot)
  | routeChargesCalc (facts : RetailDelivery)
  | fuelLicenseCalc (facts : FuelTrader)
  | terminalFuelCalc (facts : RemovalRecord)
  | petroleumFundCalc (facts : PetroleumBill)
  | superfundDutyCalc (facts : EnvironmentalCase)
  | ozoneExcisesCalc (facts : OzoneSale)
  | beverageRatesCalc (facts : DrinkTaxReturn)
  | bondedSpiritsCalc (facts : SpiritAccount)
  | alcoholScheduleCalc (facts : AlcoholCalendar)
  | beverageRecoveryCalc (facts : ExciseClaim)
  | cellarRecoveriesCalc (facts : CellarDisposition)
  | plantLicenseCalc (facts : BondedSite)
  | dealerRecordsCalc (facts : LiquorSale)
  | plantControlsCalc (facts : PlantControls)
  | industrialExciseCalc (facts : IndustrialSpirits)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | transactionSurtax (v : Judgments TradeEffect)
  | assuredSales (v : Judgments TradeEffect)
  | makerTiming (v : Judgments TradeEffect)
  | articleTax (v : Judgments TradeEffect)
  | routeCharges (v : Judgments TradeEffect)
  | fuelLicense (v : Judgments TradeEffect)
  | terminalFuel (v : Judgments TradeEffect)
  | petroleumFund (v : Judgments TradeEffect)
  | superfundDuty (v : Judgments TradeEffect)
  | ozoneExcises (v : Judgments TradeEffect)
  | beverageRates (v : Judgments TradeEffect)
  | bondedSpirits (v : Judgments TradeEffect)
  | alcoholSchedule (v : Judgments TradeEffect)
  | beverageRecovery (v : Judgments TradeEffect)
  | cellarRecoveries (v : Judgments TradeEffect)
  | plantLicense (v : Judgments TradeEffect)
  | dealerRecords (v : Judgments TradeEffect)
  | plantControls (v : Judgments TradeEffect)
  | industrialExcise (v : Judgments TradeEffect)
  | transactionSurtaxCalc (v : InvoiceCharge)
  | assuredSalesCalc (v : SaleStatus)
  | makerTimingCalc (v : EventTax)
  | articleTaxCalc (v : LotCharge)
  | routeChargesCalc (v : UserFuelCharges)
  | fuelLicenseCalc (v : FuelCompliance)
  | terminalFuelCalc (v : TerminalBill)
  | petroleumFundCalc (v : PetroleumTaxes)
  | superfundDutyCalc (v : EnvironmentalDue)
  | ozoneExcisesCalc (v : OzoneAccount)
  | beverageRatesCalc (v : DrinkAccount)
  | bondedSpiritsCalc (v : BondedResult)
  | alcoholScheduleCalc (v : AlcoholDeadline)
  | beverageRecoveryCalc (v : ExcisePayment)
  | cellarRecoveriesCalc (v : CellarAccount)
  | plantLicenseCalc (v : SiteAuthorization)
  | dealerRecordsCalc (v : DealerObligations)
  | plantControlsCalc (v : PlantObligations)
  | industrialExciseCalc (v : UseOutcome)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .transactionSurtax x => ByText.fromRule .transactionSurtax
      (ReturnsAndCollectionLaw.resolve (transactionSurtaxRule c.label) x) _ (transactionSurtax_cases c.label x)
  | .assuredSales x => ByText.fromRule .assuredSales
      (ReturnsAndCollectionLaw.resolve (assuredSalesRule c.label) x) _ (assuredSales_cases c.label x)
  | .makerTiming x => ByText.fromRule .makerTiming
      (ReturnsAndCollectionLaw.resolve (makerTimingRule c.label) x) _ (makerTiming_cases c.label x)
  | .articleTax x => ByText.fromRule .articleTax
      (ReturnsAndCollectionLaw.resolve (articleTaxRule c.label) x) _ (articleTax_cases c.label x)
  | .routeCharges x => ByText.fromRule .routeCharges
      (ReturnsAndCollectionLaw.resolve (routeChargesRule c.label) x) _ (routeCharges_cases c.label x)
  | .fuelLicense x => ByText.fromRule .fuelLicense
      (ReturnsAndCollectionLaw.resolve (fuelLicenseRule c.label) x) _ (fuelLicense_cases c.label x)
  | .terminalFuel x => ByText.fromRule .terminalFuel
      (ReturnsAndCollectionLaw.resolve (terminalFuelRule c.label) x) _ (terminalFuel_cases c.label x)
  | .petroleumFund x => ByText.fromRule .petroleumFund
      (ReturnsAndCollectionLaw.resolve (petroleumFundRule c.label) x) _ (petroleumFund_cases c.label x)
  | .superfundDuty x => ByText.fromRule .superfundDuty
      (ReturnsAndCollectionLaw.resolve (superfundDutyRule c.label) x) _ (superfundDuty_cases c.label x)
  | .ozoneExcises x => ByText.fromRule .ozoneExcises
      (ReturnsAndCollectionLaw.resolve (ozoneExcisesRule c.label) x) _ (ozoneExcises_cases c.label x)
  | .beverageRates x => ByText.fromRule .beverageRates
      (ReturnsAndCollectionLaw.resolve (beverageRatesRule c.label) x) _ (beverageRates_cases c.label x)
  | .bondedSpirits x => ByText.fromRule .bondedSpirits
      (ReturnsAndCollectionLaw.resolve (bondedSpiritsRule c.label) x) _ (bondedSpirits_cases c.label x)
  | .alcoholSchedule x => ByText.fromRule .alcoholSchedule
      (ReturnsAndCollectionLaw.resolve (alcoholScheduleRule c.label) x) _ (alcoholSchedule_cases c.label x)
  | .beverageRecovery x => ByText.fromRule .beverageRecovery
      (ReturnsAndCollectionLaw.resolve (beverageRecoveryRule c.label) x) _ (beverageRecovery_cases c.label x)
  | .cellarRecoveries x => ByText.fromRule .cellarRecoveries
      (ReturnsAndCollectionLaw.resolve (cellarRecoveriesRule c.label) x) _ (cellarRecoveries_cases c.label x)
  | .plantLicense x => ByText.fromRule .plantLicense
      (ReturnsAndCollectionLaw.resolve (plantLicenseRule c.label) x) _ (plantLicense_cases c.label x)
  | .dealerRecords x => ByText.fromRule .dealerRecords
      (ReturnsAndCollectionLaw.resolve (dealerRecordsRule c.label) x) _ (dealerRecords_cases c.label x)
  | .plantControls x => ByText.fromRule .plantControls
      (ReturnsAndCollectionLaw.resolve (plantControlsRule c.label) x) _ (plantControls_cases c.label x)
  | .industrialExcise x => ByText.fromRule .industrialExcise
      (ReturnsAndCollectionLaw.resolve (industrialExciseRule c.label) x) _ (industrialExcise_cases c.label x)
  | .transactionSurtaxCalc x => ByText.fromRule .transactionSurtaxCalc
      (ReturnsAndCollectionLaw.resolve (transactionSurtaxCalcRule c.label) x) _ (transactionSurtaxCalc_exact c.label x)
  | .assuredSalesCalc x => ByText.fromRule .assuredSalesCalc
      (ReturnsAndCollectionLaw.resolve (assuredSalesCalcRule c.label) x) _ (assuredSalesCalc_exact c.label x)
  | .makerTimingCalc x => ByText.fromRule .makerTimingCalc
      (ReturnsAndCollectionLaw.resolve (makerTimingCalcRule c.label) x) _ (makerTimingCalc_exact c.label x)
  | .articleTaxCalc x => ByText.fromRule .articleTaxCalc
      (ReturnsAndCollectionLaw.resolve (articleTaxCalcRule c.label) x) _ (articleTaxCalc_exact c.label x)
  | .routeChargesCalc x => ByText.fromRule .routeChargesCalc
      (ReturnsAndCollectionLaw.resolve (routeChargesCalcRule c.label) x) _ (routeChargesCalc_exact c.label x)
  | .fuelLicenseCalc x => ByText.fromRule .fuelLicenseCalc
      (ReturnsAndCollectionLaw.resolve (fuelLicenseCalcRule c.label) x) _ (fuelLicenseCalc_exact c.label x)
  | .terminalFuelCalc x => ByText.fromRule .terminalFuelCalc
      (ReturnsAndCollectionLaw.resolve (terminalFuelCalcRule c.label) x) _ (terminalFuelCalc_exact c.label x)
  | .petroleumFundCalc x => ByText.fromRule .petroleumFundCalc
      (ReturnsAndCollectionLaw.resolve (petroleumFundCalcRule c.label) x) _ (petroleumFundCalc_exact c.label x)
  | .superfundDutyCalc x => ByText.fromRule .superfundDutyCalc
      (ReturnsAndCollectionLaw.resolve (superfundDutyCalcRule c.label) x) _ (superfundDutyCalc_exact c.label x)
  | .ozoneExcisesCalc x => ByText.fromRule .ozoneExcisesCalc
      (ReturnsAndCollectionLaw.resolve (ozoneExcisesCalcRule c.label) x) _ (ozoneExcisesCalc_exact c.label x)
  | .beverageRatesCalc x => ByText.fromRule .beverageRatesCalc
      (ReturnsAndCollectionLaw.resolve (beverageRatesCalcRule c.label) x) _ (beverageRatesCalc_exact c.label x)
  | .bondedSpiritsCalc x => ByText.fromRule .bondedSpiritsCalc
      (ReturnsAndCollectionLaw.resolve (bondedSpiritsCalcRule c.label) x) _ (bondedSpiritsCalc_exact c.label x)
  | .alcoholScheduleCalc x => ByText.fromRule .alcoholScheduleCalc
      (ReturnsAndCollectionLaw.resolve (alcoholScheduleCalcRule c.label) x) _ (alcoholScheduleCalc_exact c.label x)
  | .beverageRecoveryCalc x => ByText.fromRule .beverageRecoveryCalc
      (ReturnsAndCollectionLaw.resolve (beverageRecoveryCalcRule c.label) x) _ (beverageRecoveryCalc_exact c.label x)
  | .cellarRecoveriesCalc x => ByText.fromRule .cellarRecoveriesCalc
      (ReturnsAndCollectionLaw.resolve (cellarRecoveriesCalcRule c.label) x) _ (cellarRecoveriesCalc_exact c.label x)
  | .plantLicenseCalc x => ByText.fromRule .plantLicenseCalc
      (ReturnsAndCollectionLaw.resolve (plantLicenseCalcRule c.label) x) _ (plantLicenseCalc_exact c.label x)
  | .dealerRecordsCalc x => ByText.fromRule .dealerRecordsCalc
      (ReturnsAndCollectionLaw.resolve (dealerRecordsCalcRule c.label) x) _ (dealerRecordsCalc_exact c.label x)
  | .plantControlsCalc x => ByText.fromRule .plantControlsCalc
      (ReturnsAndCollectionLaw.resolve (plantControlsCalcRule c.label) x) _ (plantControlsCalc_exact c.label x)
  | .industrialExciseCalc x => ByText.fromRule .industrialExciseCalc
      (ReturnsAndCollectionLaw.resolve (industrialExciseCalcRule c.label) x) _ (industrialExciseCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsTransactionSurtaxLaw

import TaxLaw.BeverageSalesAndReturns
import TaxLaw.BusinessCreditsAnnualVehicleLicensesTexts
import TaxLaw.CaliforniaRetailSchedules
import TaxLaw.CaliforniaSectorAccounts
import TaxLaw.CaliforniaVehicleReceipts
import TaxLaw.PrivateRollingStockTaxes
import TaxLaw.RecordedLocalConveyances
import TaxLaw.VehicleCountyBallots
import TaxLaw.VehicleRegistrationDelinquencies
namespace TaxLaw.BusinessCreditsAnnualVehicleLicensesLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | annualVehicleLicenses (facts : AnnualVehicleLicensesQuestion)
  | vehiclePayments (facts : VehiclePaymentsQuestion)
  | motorFeeDistributions (facts : MotorFeeDistributionsQuestion)
  | railcarValuation (facts : RailcarValuationQuestion)
  | localVehicleAssessments (facts : LocalVehicleAssessmentsQuestion)
  | realtyDocumentTax (facts : RealtyDocumentTaxQuestion)
  | beverageExcises (facts : BeverageExcisesQuestion)
  | earmarkedStateExcises (facts : EarmarkedStateExcisesQuestion)
  | retailTransitionTax (facts : RetailTransitionTaxQuestion)
  | annualVehicleLicensesCalc (facts : AnnualVehicle)
  | vehiclePaymentsCalc (facts : VehicleCollection)
  | motorFeeDistributionsCalc (facts : MotorTreasuryPeriod)
  | railcarValuationCalc (facts : CaliforniaRailRoll)
  | localVehicleAssessmentsCalc (facts : CountyVehicleMeasures)
  | realtyDocumentTaxCalc (facts : DocumentTransfer)
  | beverageExcisesCalc (facts : BeverageDisposition)
  | earmarkedStateExcisesCalc (facts : CaliforniaBusinessExcises)
  | retailTransitionTaxCalc (facts : CommercialRetailFacts)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | annualVehicleLicenses (v : Judgments TradeEffect)
  | vehiclePayments (v : Judgments TradeEffect)
  | motorFeeDistributions (v : Judgments TradeEffect)
  | railcarValuation (v : Judgments TradeEffect)
  | localVehicleAssessments (v : Judgments TradeEffect)
  | realtyDocumentTax (v : Judgments TradeEffect)
  | beverageExcises (v : Judgments TradeEffect)
  | earmarkedStateExcises (v : Judgments TradeEffect)
  | retailTransitionTax (v : Judgments TradeEffect)
  | annualVehicleLicensesCalc (v : VehicleLicenseAssessment)
  | vehiclePaymentsCalc (v : VehicleAccount)
  | motorFeeDistributionsCalc (v : VehicleTaxDeposits)
  | railcarValuationCalc (v : CaliforniaRailAudit)
  | localVehicleAssessmentsCalc (v : CountyVehicleCharges)
  | realtyDocumentTaxCalc (v : LocalTransferResult)
  | beverageExcisesCalc (v : BeverageAmounts)
  | earmarkedStateExcisesCalc (v : SectorReceipts)
  | retailTransitionTaxCalc (v : CommercialRetailTaxes)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .annualVehicleLicenses x => ByText.fromRule .annualVehicleLicenses
      (ReturnsAndCollectionLaw.resolve (annualVehicleLicensesRule c.label) x) _ (annualVehicleLicenses_cases c.label x)
  | .vehiclePayments x => ByText.fromRule .vehiclePayments
      (ReturnsAndCollectionLaw.resolve (vehiclePaymentsRule c.label) x) _ (vehiclePayments_cases c.label x)
  | .motorFeeDistributions x => ByText.fromRule .motorFeeDistributions
      (ReturnsAndCollectionLaw.resolve (motorFeeDistributionsRule c.label) x) _ (motorFeeDistributions_cases c.label x)
  | .railcarValuation x => ByText.fromRule .railcarValuation
      (ReturnsAndCollectionLaw.resolve (railcarValuationRule c.label) x) _ (railcarValuation_cases c.label x)
  | .localVehicleAssessments x => ByText.fromRule .localVehicleAssessments
      (ReturnsAndCollectionLaw.resolve (localVehicleAssessmentsRule c.label) x) _ (localVehicleAssessments_cases c.label x)
  | .realtyDocumentTax x => ByText.fromRule .realtyDocumentTax
      (ReturnsAndCollectionLaw.resolve (realtyDocumentTaxRule c.label) x) _ (realtyDocumentTax_cases c.label x)
  | .beverageExcises x => ByText.fromRule .beverageExcises
      (ReturnsAndCollectionLaw.resolve (beverageExcisesRule c.label) x) _ (beverageExcises_cases c.label x)
  | .earmarkedStateExcises x => ByText.fromRule .earmarkedStateExcises
      (ReturnsAndCollectionLaw.resolve (earmarkedStateExcisesRule c.label) x) _ (earmarkedStateExcises_cases c.label x)
  | .retailTransitionTax x => ByText.fromRule .retailTransitionTax
      (ReturnsAndCollectionLaw.resolve (retailTransitionTaxRule c.label) x) _ (retailTransitionTax_cases c.label x)
  | .annualVehicleLicensesCalc x => ByText.fromRule .annualVehicleLicensesCalc
      (ReturnsAndCollectionLaw.resolve (annualVehicleLicensesCalcRule c.label) x) _ (annualVehicleLicensesCalc_exact c.label x)
  | .vehiclePaymentsCalc x => ByText.fromRule .vehiclePaymentsCalc
      (ReturnsAndCollectionLaw.resolve (vehiclePaymentsCalcRule c.label) x) _ (vehiclePaymentsCalc_exact c.label x)
  | .motorFeeDistributionsCalc x => ByText.fromRule .motorFeeDistributionsCalc
      (ReturnsAndCollectionLaw.resolve (motorFeeDistributionsCalcRule c.label) x) _ (motorFeeDistributionsCalc_exact c.label x)
  | .railcarValuationCalc x => ByText.fromRule .railcarValuationCalc
      (ReturnsAndCollectionLaw.resolve (railcarValuationCalcRule c.label) x) _ (railcarValuationCalc_exact c.label x)
  | .localVehicleAssessmentsCalc x => ByText.fromRule .localVehicleAssessmentsCalc
      (ReturnsAndCollectionLaw.resolve (localVehicleAssessmentsCalcRule c.label) x) _ (localVehicleAssessmentsCalc_exact c.label x)
  | .realtyDocumentTaxCalc x => ByText.fromRule .realtyDocumentTaxCalc
      (ReturnsAndCollectionLaw.resolve (realtyDocumentTaxCalcRule c.label) x) _ (realtyDocumentTaxCalc_exact c.label x)
  | .beverageExcisesCalc x => ByText.fromRule .beverageExcisesCalc
      (ReturnsAndCollectionLaw.resolve (beverageExcisesCalcRule c.label) x) _ (beverageExcisesCalc_exact c.label x)
  | .earmarkedStateExcisesCalc x => ByText.fromRule .earmarkedStateExcisesCalc
      (ReturnsAndCollectionLaw.resolve (earmarkedStateExcisesCalcRule c.label) x) _ (earmarkedStateExcisesCalc_exact c.label x)
  | .retailTransitionTaxCalc x => ByText.fromRule .retailTransitionTaxCalc
      (ReturnsAndCollectionLaw.resolve (retailTransitionTaxCalcRule c.label) x) _ (retailTransitionTaxCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsAnnualVehicleLicensesLaw

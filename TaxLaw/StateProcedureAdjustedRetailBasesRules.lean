import TaxLaw.CaliforniaManufacturedHomesAndAppeals
import TaxLaw.CaliforniaMarketplaceAndCollection
import TaxLaw.CaliforniaRetailDefinitions
import TaxLaw.CaliforniaRetailSellerPermits
import TaxLaw.CaliforniaRetailTaxBases
import TaxLaw.CaliforniaRetailTaxComponents
import TaxLaw.CaliforniaTransportAndHousingSales
import TaxLaw.StateProcedureAdjustedRetailBasesTexts
namespace TaxLaw.StateProcedureAdjustedRetailBasesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | adjustedRetailBases (facts : AdjustedRetailBasesQuestion)
  | mobileRetailBases (facts : MobileRetailBasesQuestion)
  | registeredAssetSales (facts : RegisteredAssetSalesQuestion)
  | registeredAssetPayments (facts : RegisteredAssetPaymentsQuestion)
  | manufacturedValues (facts : ManufacturedValuesQuestion)
  | manufacturedAdministration (facts : ManufacturedAdministrationQuestion)
  | assessmentAdvocate (facts : AssessmentAdvocateQuestion)
  | retailRateChanges (facts : RetailRateChangesQuestion)
  | dieselSalesAndTransit (facts : DieselSalesAndTransitQuestion)
  | ordinaryAndDigitalSale (facts : OrdinaryAndDigitalSaleQuestion)
  | retailCapacityAndCounterfeit (facts : RetailCapacityAndCounterfeitQuestion)
  | retailInvoiceMeasure (facts : RetailInvoiceMeasureQuestion)
  | recognizedTransferExceptions (facts : RecognizedTransferExceptionsQuestion)
  | specialRetailConsumers (facts : SpecialRetailConsumersQuestion)
  | admissionToRetailAgreement (facts : AdmissionToRetailAgreementQuestion)
  | marketParticipantsAndCap (facts : MarketParticipantsAndCapQuestion)
  | retailEngagementAndReceipts (facts : RetailEngagementAndReceiptsQuestion)
  | retailSellerLicensing (facts : RetailSellerLicensingQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | adjustedRetailBases (v : Judgments RegionalEffect)
  | mobileRetailBases (v : Judgments RegionalEffect)
  | registeredAssetSales (v : Judgments RegionalEffect)
  | registeredAssetPayments (v : Judgments RegionalEffect)
  | manufacturedValues (v : Judgments RegionalEffect)
  | manufacturedAdministration (v : Judgments RegionalEffect)
  | assessmentAdvocate (v : Judgments RegionalEffect)
  | retailRateChanges (v : Judgments RegionalEffect)
  | dieselSalesAndTransit (v : Judgments RegionalEffect)
  | ordinaryAndDigitalSale (v : Judgments RegionalEffect)
  | retailCapacityAndCounterfeit (v : Judgments RegionalEffect)
  | retailInvoiceMeasure (v : Judgments RegionalEffect)
  | recognizedTransferExceptions (v : Judgments RegionalEffect)
  | specialRetailConsumers (v : Judgments RegionalEffect)
  | admissionToRetailAgreement (v : Judgments RegionalEffect)
  | marketParticipantsAndCap (v : Judgments RegionalEffect)
  | retailEngagementAndReceipts (v : Judgments RegionalEffect)
  | retailSellerLicensing (v : Judgments RegionalEffect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .adjustedRetailBases x => ByText.fromRule .adjustedRetailBases
      (ReturnsAndCollectionLaw.resolve (adjustedRetailBasesRule c.label) x) _ (adjustedRetailBases_cases c.label x)
  | .mobileRetailBases x => ByText.fromRule .mobileRetailBases
      (ReturnsAndCollectionLaw.resolve (mobileRetailBasesRule c.label) x) _ (mobileRetailBases_cases c.label x)
  | .registeredAssetSales x => ByText.fromRule .registeredAssetSales
      (ReturnsAndCollectionLaw.resolve (registeredAssetSalesRule c.label) x) _ (registeredAssetSales_cases c.label x)
  | .registeredAssetPayments x => ByText.fromRule .registeredAssetPayments
      (ReturnsAndCollectionLaw.resolve (registeredAssetPaymentsRule c.label) x) _ (registeredAssetPayments_cases c.label x)
  | .manufacturedValues x => ByText.fromRule .manufacturedValues
      (ReturnsAndCollectionLaw.resolve (manufacturedValuesRule c.label) x) _ (manufacturedValues_cases c.label x)
  | .manufacturedAdministration x => ByText.fromRule .manufacturedAdministration
      (ReturnsAndCollectionLaw.resolve (manufacturedAdministrationRule c.label) x) _ (manufacturedAdministration_cases c.label x)
  | .assessmentAdvocate x => ByText.fromRule .assessmentAdvocate
      (ReturnsAndCollectionLaw.resolve (assessmentAdvocateRule c.label) x) _ (assessmentAdvocate_cases c.label x)
  | .retailRateChanges x => ByText.fromRule .retailRateChanges
      (ReturnsAndCollectionLaw.resolve (retailRateChangesRule c.label) x) _ (retailRateChanges_cases c.label x)
  | .dieselSalesAndTransit x => ByText.fromRule .dieselSalesAndTransit
      (ReturnsAndCollectionLaw.resolve (dieselSalesAndTransitRule c.label) x) _ (dieselSalesAndTransit_cases c.label x)
  | .ordinaryAndDigitalSale x => ByText.fromRule .ordinaryAndDigitalSale
      (ReturnsAndCollectionLaw.resolve (ordinaryAndDigitalSaleRule c.label) x) _ (ordinaryAndDigitalSale_cases c.label x)
  | .retailCapacityAndCounterfeit x => ByText.fromRule .retailCapacityAndCounterfeit
      (ReturnsAndCollectionLaw.resolve (retailCapacityAndCounterfeitRule c.label) x) _ (retailCapacityAndCounterfeit_cases c.label x)
  | .retailInvoiceMeasure x => ByText.fromRule .retailInvoiceMeasure
      (ReturnsAndCollectionLaw.resolve (retailInvoiceMeasureRule c.label) x) _ (retailInvoiceMeasure_cases c.label x)
  | .recognizedTransferExceptions x => ByText.fromRule .recognizedTransferExceptions
      (ReturnsAndCollectionLaw.resolve (recognizedTransferExceptionsRule c.label) x) _ (recognizedTransferExceptions_cases c.label x)
  | .specialRetailConsumers x => ByText.fromRule .specialRetailConsumers
      (ReturnsAndCollectionLaw.resolve (specialRetailConsumersRule c.label) x) _ (specialRetailConsumers_cases c.label x)
  | .admissionToRetailAgreement x => ByText.fromRule .admissionToRetailAgreement
      (ReturnsAndCollectionLaw.resolve (admissionToRetailAgreementRule c.label) x) _ (admissionToRetailAgreement_cases c.label x)
  | .marketParticipantsAndCap x => ByText.fromRule .marketParticipantsAndCap
      (ReturnsAndCollectionLaw.resolve (marketParticipantsAndCapRule c.label) x) _ (marketParticipantsAndCap_cases c.label x)
  | .retailEngagementAndReceipts x => ByText.fromRule .retailEngagementAndReceipts
      (ReturnsAndCollectionLaw.resolve (retailEngagementAndReceiptsRule c.label) x) _ (retailEngagementAndReceipts_cases c.label x)
  | .retailSellerLicensing x => ByText.fromRule .retailSellerLicensing
      (ReturnsAndCollectionLaw.resolve (retailSellerLicensingRule c.label) x) _ (retailSellerLicensing_cases c.label x)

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
end TaxLaw.StateProcedureAdjustedRetailBasesLaw

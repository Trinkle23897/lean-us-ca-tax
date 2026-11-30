import TaxLaw.CaliforniaEquipmentAndCarrierSales
import TaxLaw.CaliforniaFoodAndMuseumSales
import TaxLaw.CaliforniaIndustrialPurchaseRelief
import TaxLaw.CaliforniaMediaAndMedicalRelief
import TaxLaw.CaliforniaRetailLossAndCare
import TaxLaw.CaliforniaRetailSellerPermits
import TaxLaw.CaliforniaRetailTaxpayerRights
import TaxLaw.CaliforniaSalesReturnsAndPrepayments
import TaxLaw.StateProcedureVendorEventsAndFarmSalesTexts
namespace TaxLaw.StateProcedureVendorEventsAndFarmSalesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | vendorEventsAndFarmSales (facts : VendorEventsAndFarmSalesQuestion)
  | retailStockAndImport (facts : RetailStockAndImportQuestion)
  | chargedOffRetailTax (facts : ChargedOffRetailTaxQuestion)
  | homeSupportSalesApproval (facts : HomeSupportSalesApprovalQuestion)
  | diningAndFoodGoods (facts : DiningAndFoodGoodsQuestion)
  | volunteerAndMachineSales (facts : VolunteerAndMachineSalesQuestion)
  | collectionAndSchoolLoans (facts : CollectionAndSchoolLoansQuestion)
  | retailMediaRights (facts : RetailMediaRightsQuestion)
  | healthAndCareSales (facts : HealthAndCareSalesQuestion)
  | exemptPurposeCertificates (facts : ExemptPurposeCertificatesQuestion)
  | fleetAndOutboundSales (facts : FleetAndOutboundSalesQuestion)
  | airAndMarineCarrierSales (facts : AirAndMarineCarrierSalesQuestion)
  | industrySupplyPurchases (facts : IndustrySupplyPurchasesQuestion)
  | historicContractRelief (facts : HistoricContractReliefQuestion)
  | factoryAndMediaEquipment (facts : FactoryAndMediaEquipmentQuestion)
  | periodicRetailFiling (facts : PeriodicRetailFilingQuestion)
  | annualUseAndLimit (facts : AnnualUseAndLimitQuestion)
  | specialSalesNotice (facts : SpecialSalesNoticeQuestion)
  | motorRetailAdvances (facts : MotorRetailAdvancesQuestion)
  | salesActSafeguards (facts : SalesActSafeguardsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | vendorEventsAndFarmSales (v : Judgments RegionalEffect)
  | retailStockAndImport (v : Judgments RegionalEffect)
  | chargedOffRetailTax (v : Judgments RegionalEffect)
  | homeSupportSalesApproval (v : Judgments RegionalEffect)
  | diningAndFoodGoods (v : Judgments RegionalEffect)
  | volunteerAndMachineSales (v : Judgments RegionalEffect)
  | collectionAndSchoolLoans (v : Judgments RegionalEffect)
  | retailMediaRights (v : Judgments RegionalEffect)
  | healthAndCareSales (v : Judgments RegionalEffect)
  | exemptPurposeCertificates (v : Judgments RegionalEffect)
  | fleetAndOutboundSales (v : Judgments RegionalEffect)
  | airAndMarineCarrierSales (v : Judgments RegionalEffect)
  | industrySupplyPurchases (v : Judgments RegionalEffect)
  | historicContractRelief (v : Judgments RegionalEffect)
  | factoryAndMediaEquipment (v : Judgments RegionalEffect)
  | periodicRetailFiling (v : Judgments RegionalEffect)
  | annualUseAndLimit (v : Judgments RegionalEffect)
  | specialSalesNotice (v : Judgments RegionalEffect)
  | motorRetailAdvances (v : Judgments FuelEffect)
  | salesActSafeguards (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .vendorEventsAndFarmSales x => ByText.fromRule .vendorEventsAndFarmSales
      (ReturnsAndCollectionLaw.resolve (vendorEventsAndFarmSalesRule c.label) x) _ (vendorEventsAndFarmSales_cases c.label x)
  | .retailStockAndImport x => ByText.fromRule .retailStockAndImport
      (ReturnsAndCollectionLaw.resolve (retailStockAndImportRule c.label) x) _ (retailStockAndImport_cases c.label x)
  | .chargedOffRetailTax x => ByText.fromRule .chargedOffRetailTax
      (ReturnsAndCollectionLaw.resolve (chargedOffRetailTaxRule c.label) x) _ (chargedOffRetailTax_cases c.label x)
  | .homeSupportSalesApproval x => ByText.fromRule .homeSupportSalesApproval
      (ReturnsAndCollectionLaw.resolve (homeSupportSalesApprovalRule c.label) x) _ (homeSupportSalesApproval_cases c.label x)
  | .diningAndFoodGoods x => ByText.fromRule .diningAndFoodGoods
      (ReturnsAndCollectionLaw.resolve (diningAndFoodGoodsRule c.label) x) _ (diningAndFoodGoods_cases c.label x)
  | .volunteerAndMachineSales x => ByText.fromRule .volunteerAndMachineSales
      (ReturnsAndCollectionLaw.resolve (volunteerAndMachineSalesRule c.label) x) _ (volunteerAndMachineSales_cases c.label x)
  | .collectionAndSchoolLoans x => ByText.fromRule .collectionAndSchoolLoans
      (ReturnsAndCollectionLaw.resolve (collectionAndSchoolLoansRule c.label) x) _ (collectionAndSchoolLoans_cases c.label x)
  | .retailMediaRights x => ByText.fromRule .retailMediaRights
      (ReturnsAndCollectionLaw.resolve (retailMediaRightsRule c.label) x) _ (retailMediaRights_cases c.label x)
  | .healthAndCareSales x => ByText.fromRule .healthAndCareSales
      (ReturnsAndCollectionLaw.resolve (healthAndCareSalesRule c.label) x) _ (healthAndCareSales_cases c.label x)
  | .exemptPurposeCertificates x => ByText.fromRule .exemptPurposeCertificates
      (ReturnsAndCollectionLaw.resolve (exemptPurposeCertificatesRule c.label) x) _ (exemptPurposeCertificates_cases c.label x)
  | .fleetAndOutboundSales x => ByText.fromRule .fleetAndOutboundSales
      (ReturnsAndCollectionLaw.resolve (fleetAndOutboundSalesRule c.label) x) _ (fleetAndOutboundSales_cases c.label x)
  | .airAndMarineCarrierSales x => ByText.fromRule .airAndMarineCarrierSales
      (ReturnsAndCollectionLaw.resolve (airAndMarineCarrierSalesRule c.label) x) _ (airAndMarineCarrierSales_cases c.label x)
  | .industrySupplyPurchases x => ByText.fromRule .industrySupplyPurchases
      (ReturnsAndCollectionLaw.resolve (industrySupplyPurchasesRule c.label) x) _ (industrySupplyPurchases_cases c.label x)
  | .historicContractRelief x => ByText.fromRule .historicContractRelief
      (ReturnsAndCollectionLaw.resolve (historicContractReliefRule c.label) x) _ (historicContractRelief_cases c.label x)
  | .factoryAndMediaEquipment x => ByText.fromRule .factoryAndMediaEquipment
      (ReturnsAndCollectionLaw.resolve (factoryAndMediaEquipmentRule c.label) x) _ (factoryAndMediaEquipment_cases c.label x)
  | .periodicRetailFiling x => ByText.fromRule .periodicRetailFiling
      (ReturnsAndCollectionLaw.resolve (periodicRetailFilingRule c.label) x) _ (periodicRetailFiling_cases c.label x)
  | .annualUseAndLimit x => ByText.fromRule .annualUseAndLimit
      (ReturnsAndCollectionLaw.resolve (annualUseAndLimitRule c.label) x) _ (annualUseAndLimit_cases c.label x)
  | .specialSalesNotice x => ByText.fromRule .specialSalesNotice
      (ReturnsAndCollectionLaw.resolve (specialSalesNoticeRule c.label) x) _ (specialSalesNotice_cases c.label x)
  | .motorRetailAdvances x => ByText.fromRule .motorRetailAdvances
      (ReturnsAndCollectionLaw.resolve (motorRetailAdvancesRule c.label) x) _ (motorRetailAdvances_cases c.label x)
  | .salesActSafeguards x => ByText.fromRule .salesActSafeguards
      (ReturnsAndCollectionLaw.resolve (salesActSafeguardsRule c.label) x) _ (salesActSafeguards_cases c.label x)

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
end TaxLaw.StateProcedureVendorEventsAndFarmSalesLaw

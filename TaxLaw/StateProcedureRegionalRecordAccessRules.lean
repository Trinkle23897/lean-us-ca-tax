import TaxLaw.CaliforniaEntityElectionLaw
import TaxLaw.CaliforniaFuelExemptions
import TaxLaw.CaliforniaFuelTransactions
import TaxLaw.CaliforniaInterstateFuel
import TaxLaw.CaliforniaReferredCollections
import TaxLaw.CaliforniaRoadFuels
import TaxLaw.GovernmentAccessToTaxRecords
import TaxLaw.OperatorFuelRecords
import TaxLaw.StateProcedureRegionalRecordAccessTexts
namespace TaxLaw.StateProcedureRegionalRecordAccessLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | regionalRecordAccess (facts : RegionalRecordAccessQuestion)
  | salesDataIncident (facts : SalesDataIncidentQuestion)
  | chargeOffset (facts : ChargeOffsetQuestion)
  | fuelOperatorReports (facts : FuelOperatorReportsQuestion)
  | rackFiles (facts : RackFilesQuestion)
  | publicDieselReturns (facts : PublicDieselReturnsQuestion)
  | dieselVisits (facts : DieselVisitsQuestion)
  | badDieselAccounts (facts : BadDieselAccountsQuestion)
  | motorDebtOrder (facts : MotorDebtOrderQuestion)
  | cigaretteCarrierSales (facts : CigaretteCarrierSalesQuestion)
  | supplierRoles (facts : SupplierRolesQuestion)
  | fuelRevocation (facts : FuelRevocationQuestion)
  | combinedFuelPermits (facts : CombinedFuelPermitsQuestion)
  | fuelLicenseHearing (facts : FuelLicenseHearingQuestion)
  | initialStockTax (facts : InitialStockTaxQuestion)
  | raisedStockTax (facts : RaisedStockTaxQuestion)
  | fuelRefineryMovements (facts : FuelRefineryMovementsQuestion)
  | rackJointTax (facts : RackJointTaxQuestion)
  | twoPartyFuelRemittance (facts : TwoPartyFuelRemittanceQuestion)
  | divertedSupplierFuel (facts : DivertedSupplierFuelQuestion)
  | dieselComposition (facts : DieselCompositionQuestion)
  | fuelConveyance (facts : FuelConveyanceQuestion)
  | highwayFuelParticipants (facts : HighwayFuelParticipantsQuestion)
  | highwayBackupTax (facts : HighwayBackupTaxQuestion)
  | fuelTransactionsExempt (facts : FuelTransactionsExemptQuestion)
  | motorPurchaseCards (facts : MotorPurchaseCardsQuestion)
  | transitOperations (facts : TransitOperationsQuestion)
  | schoolFuelTransfer (facts : SchoolFuelTransferQuestion)
  | dyedHighwayUsage (facts : DyedHighwayUsageQuestion)
  | dyeWarnings (facts : DyeWarningsQuestion)
  | dyePenalties (facts : DyePenaltiesQuestion)
  | falseFuelExemption (facts : FalseFuelExemptionQuestion)
  | unlicensedFuelTax (facts : UnlicensedFuelTaxQuestion)
  | fuelPenaltyContest (facts : FuelPenaltyContestQuestion)
  | divertedFuelOffense (facts : DivertedFuelOffenseQuestion)
  | falseFilingOffenses (facts : FalseFilingOffensesQuestion)
  | ordinaryMotorViolation (facts : OrdinaryMotorViolationQuestion)
  | stateFuelRates (facts : StateFuelRatesQuestion)
  | interstateDieselAccounts (facts : InterstateDieselAccountsQuestion)
  | dieselPriceSeries (facts : DieselPriceSeriesQuestion)
  | fuelFourDayEntry (facts : FuelFourDayEntryQuestion)
  | reciprocalFuelAgreements (facts : ReciprocalFuelAgreementsQuestion)
  | iftaFuelPowers (facts : IftaFuelPowersQuestion)
  | iftaFuelDecals (facts : IftaFuelDecalsQuestion)
  | iftaInformation (facts : IftaInformationQuestion)
  | alternativeFuelAnnual (facts : AlternativeFuelAnnualQuestion)
  | coveredUseFuels (facts : CoveredUseFuelsQuestion)
  | alternativeRoads (facts : AlternativeRoadsQuestion)
  | farmConstructionUse (facts : FarmConstructionUseQuestion)
  | federalRoadFuel (facts : FederalRoadFuelQuestion)
  | aircraftJetUsers (facts : AircraftJetUsersQuestion)
  | generalUseFuel (facts : GeneralUseFuelQuestion)
  | specificUseFuel (facts : SpecificUseFuelQuestion)
  | useFuelQuarterly (facts : UseFuelQuarterlyQuestion)
  | vendorUseCollections (facts : VendorUseCollectionsQuestion)
  | publicFuelTransfer (facts : PublicFuelTransferQuestion)
  | formerFuelVendor (facts : FormerFuelVendorQuestion)
  | useRefundFund (facts : UseRefundFundQuestion)
  | pteEntityDefinition (facts : PteEntityDefinitionQuestion)
  | pteElectiveIncome (facts : PteElectiveIncomeQuestion)
  | pteEntityInstallments (facts : PteEntityInstallmentsQuestion)
  | pteStatutoryWindows (facts : PteStatutoryWindowsQuestion)
  | dmvReferredCharges (facts : DmvReferredChargesQuestion)
  | criminalCourtReferrals (facts : CriminalCourtReferralsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | regionalRecordAccess (v : Judgments Effect)
  | salesDataIncident (v : Judgments Effect)
  | chargeOffset (v : Judgments RegionalEffect)
  | fuelOperatorReports (v : Judgments Effect)
  | rackFiles (v : Judgments Effect)
  | publicDieselReturns (v : Judgments Effect)
  | dieselVisits (v : Judgments Effect)
  | badDieselAccounts (v : Judgments Effect)
  | motorDebtOrder (v : Judgments Effect)
  | cigaretteCarrierSales (v : Judgments Effect)
  | supplierRoles (v : Judgments Effect)
  | fuelRevocation (v : Judgments Effect)
  | combinedFuelPermits (v : Judgments Effect)
  | fuelLicenseHearing (v : Judgments Effect)
  | initialStockTax (v : Judgments FuelEffect)
  | raisedStockTax (v : Judgments FuelEffect)
  | fuelRefineryMovements (v : Judgments FuelEffect)
  | rackJointTax (v : Judgments FuelEffect)
  | twoPartyFuelRemittance (v : Judgments Effect)
  | divertedSupplierFuel (v : Judgments Effect)
  | dieselComposition (v : Judgments Effect)
  | fuelConveyance (v : Judgments Effect)
  | highwayFuelParticipants (v : Judgments Effect)
  | highwayBackupTax (v : Judgments FuelEffect)
  | fuelTransactionsExempt (v : Judgments FuelEffect)
  | motorPurchaseCards (v : Judgments Effect)
  | transitOperations (v : Judgments FuelEffect)
  | schoolFuelTransfer (v : Judgments Effect)
  | dyedHighwayUsage (v : Judgments Effect)
  | dyeWarnings (v : Judgments Effect)
  | dyePenalties (v : Judgments Effect)
  | falseFuelExemption (v : Judgments FuelEffect)
  | unlicensedFuelTax (v : Judgments FuelEffect)
  | fuelPenaltyContest (v : Judgments FuelEffect)
  | divertedFuelOffense (v : Judgments ShippingEffect)
  | falseFilingOffenses (v : Judgments Effect)
  | ordinaryMotorViolation (v : Judgments Effect)
  | stateFuelRates (v : Judgments FuelEffect)
  | interstateDieselAccounts (v : Judgments FuelEffect)
  | dieselPriceSeries (v : Judgments FuelEffect)
  | fuelFourDayEntry (v : Judgments FuelEffect)
  | reciprocalFuelAgreements (v : Judgments Effect)
  | iftaFuelPowers (v : Judgments Effect)
  | iftaFuelDecals (v : Judgments Effect)
  | iftaInformation (v : Judgments Effect)
  | alternativeFuelAnnual (v : Judgments RegionalEffect)
  | coveredUseFuels (v : Judgments RegionalEffect)
  | alternativeRoads (v : Judgments RegionalEffect)
  | farmConstructionUse (v : Judgments RegionalEffect)
  | federalRoadFuel (v : Judgments FuelEffect)
  | aircraftJetUsers (v : Judgments FuelEffect)
  | generalUseFuel (v : Judgments RegionalEffect)
  | specificUseFuel (v : Judgments RegionalEffect)
  | useFuelQuarterly (v : Judgments RegionalEffect)
  | vendorUseCollections (v : Judgments RegionalEffect)
  | publicFuelTransfer (v : Judgments Effect)
  | formerFuelVendor (v : Judgments Effect)
  | useRefundFund (v : Judgments Effect)
  | pteEntityDefinition (v : Judgments Effect)
  | pteElectiveIncome (v : Judgments Effect)
  | pteEntityInstallments (v : Judgments Effect)
  | pteStatutoryWindows (v : Judgments Effect)
  | dmvReferredCharges (v : Judgments Effect)
  | criminalCourtReferrals (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .regionalRecordAccess x => ByText.fromRule .regionalRecordAccess
      (ReturnsAndCollectionLaw.resolve (regionalRecordAccessRule c.label) x) _ (regionalRecordAccess_cases c.label x)
  | .salesDataIncident x => ByText.fromRule .salesDataIncident
      (ReturnsAndCollectionLaw.resolve (salesDataIncidentRule c.label) x) _ (salesDataIncident_cases c.label x)
  | .chargeOffset x => ByText.fromRule .chargeOffset
      (ReturnsAndCollectionLaw.resolve (chargeOffsetRule c.label) x) _ (chargeOffset_cases c.label x)
  | .fuelOperatorReports x => ByText.fromRule .fuelOperatorReports
      (ReturnsAndCollectionLaw.resolve (fuelOperatorReportsRule c.label) x) _ (fuelOperatorReports_cases c.label x)
  | .rackFiles x => ByText.fromRule .rackFiles
      (ReturnsAndCollectionLaw.resolve (rackFilesRule c.label) x) _ (rackFiles_cases c.label x)
  | .publicDieselReturns x => ByText.fromRule .publicDieselReturns
      (ReturnsAndCollectionLaw.resolve (publicDieselReturnsRule c.label) x) _ (publicDieselReturns_cases c.label x)
  | .dieselVisits x => ByText.fromRule .dieselVisits
      (ReturnsAndCollectionLaw.resolve (dieselVisitsRule c.label) x) _ (dieselVisits_cases c.label x)
  | .badDieselAccounts x => ByText.fromRule .badDieselAccounts
      (ReturnsAndCollectionLaw.resolve (badDieselAccountsRule c.label) x) _ (badDieselAccounts_cases c.label x)
  | .motorDebtOrder x => ByText.fromRule .motorDebtOrder
      (ReturnsAndCollectionLaw.resolve (motorDebtOrderRule c.label) x) _ (motorDebtOrder_cases c.label x)
  | .cigaretteCarrierSales x => ByText.fromRule .cigaretteCarrierSales
      (ReturnsAndCollectionLaw.resolve (cigaretteCarrierSalesRule c.label) x) _ (cigaretteCarrierSales_cases c.label x)
  | .supplierRoles x => ByText.fromRule .supplierRoles
      (ReturnsAndCollectionLaw.resolve (supplierRolesRule c.label) x) _ (supplierRoles_cases c.label x)
  | .fuelRevocation x => ByText.fromRule .fuelRevocation
      (ReturnsAndCollectionLaw.resolve (fuelRevocationRule c.label) x) _ (fuelRevocation_cases c.label x)
  | .combinedFuelPermits x => ByText.fromRule .combinedFuelPermits
      (ReturnsAndCollectionLaw.resolve (combinedFuelPermitsRule c.label) x) _ (combinedFuelPermits_cases c.label x)
  | .fuelLicenseHearing x => ByText.fromRule .fuelLicenseHearing
      (ReturnsAndCollectionLaw.resolve (fuelLicenseHearingRule c.label) x) _ (fuelLicenseHearing_cases c.label x)
  | .initialStockTax x => ByText.fromRule .initialStockTax
      (ReturnsAndCollectionLaw.resolve (initialStockTaxRule c.label) x) _ (initialStockTax_cases c.label x)
  | .raisedStockTax x => ByText.fromRule .raisedStockTax
      (ReturnsAndCollectionLaw.resolve (raisedStockTaxRule c.label) x) _ (raisedStockTax_cases c.label x)
  | .fuelRefineryMovements x => ByText.fromRule .fuelRefineryMovements
      (ReturnsAndCollectionLaw.resolve (fuelRefineryMovementsRule c.label) x) _ (fuelRefineryMovements_cases c.label x)
  | .rackJointTax x => ByText.fromRule .rackJointTax
      (ReturnsAndCollectionLaw.resolve (rackJointTaxRule c.label) x) _ (rackJointTax_cases c.label x)
  | .twoPartyFuelRemittance x => ByText.fromRule .twoPartyFuelRemittance
      (ReturnsAndCollectionLaw.resolve (twoPartyFuelRemittanceRule c.label) x) _ (twoPartyFuelRemittance_cases c.label x)
  | .divertedSupplierFuel x => ByText.fromRule .divertedSupplierFuel
      (ReturnsAndCollectionLaw.resolve (divertedSupplierFuelRule c.label) x) _ (divertedSupplierFuel_cases c.label x)
  | .dieselComposition x => ByText.fromRule .dieselComposition
      (ReturnsAndCollectionLaw.resolve (dieselCompositionRule c.label) x) _ (dieselComposition_cases c.label x)
  | .fuelConveyance x => ByText.fromRule .fuelConveyance
      (ReturnsAndCollectionLaw.resolve (fuelConveyanceRule c.label) x) _ (fuelConveyance_cases c.label x)
  | .highwayFuelParticipants x => ByText.fromRule .highwayFuelParticipants
      (ReturnsAndCollectionLaw.resolve (highwayFuelParticipantsRule c.label) x) _ (highwayFuelParticipants_cases c.label x)
  | .highwayBackupTax x => ByText.fromRule .highwayBackupTax
      (ReturnsAndCollectionLaw.resolve (highwayBackupTaxRule c.label) x) _ (highwayBackupTax_cases c.label x)
  | .fuelTransactionsExempt x => ByText.fromRule .fuelTransactionsExempt
      (ReturnsAndCollectionLaw.resolve (fuelTransactionsExemptRule c.label) x) _ (fuelTransactionsExempt_cases c.label x)
  | .motorPurchaseCards x => ByText.fromRule .motorPurchaseCards
      (ReturnsAndCollectionLaw.resolve (motorPurchaseCardsRule c.label) x) _ (motorPurchaseCards_cases c.label x)
  | .transitOperations x => ByText.fromRule .transitOperations
      (ReturnsAndCollectionLaw.resolve (transitOperationsRule c.label) x) _ (transitOperations_cases c.label x)
  | .schoolFuelTransfer x => ByText.fromRule .schoolFuelTransfer
      (ReturnsAndCollectionLaw.resolve (schoolFuelTransferRule c.label) x) _ (schoolFuelTransfer_cases c.label x)
  | .dyedHighwayUsage x => ByText.fromRule .dyedHighwayUsage
      (ReturnsAndCollectionLaw.resolve (dyedHighwayUsageRule c.label) x) _ (dyedHighwayUsage_cases c.label x)
  | .dyeWarnings x => ByText.fromRule .dyeWarnings
      (ReturnsAndCollectionLaw.resolve (dyeWarningsRule c.label) x) _ (dyeWarnings_cases c.label x)
  | .dyePenalties x => ByText.fromRule .dyePenalties
      (ReturnsAndCollectionLaw.resolve (dyePenaltiesRule c.label) x) _ (dyePenalties_cases c.label x)
  | .falseFuelExemption x => ByText.fromRule .falseFuelExemption
      (ReturnsAndCollectionLaw.resolve (falseFuelExemptionRule c.label) x) _ (falseFuelExemption_cases c.label x)
  | .unlicensedFuelTax x => ByText.fromRule .unlicensedFuelTax
      (ReturnsAndCollectionLaw.resolve (unlicensedFuelTaxRule c.label) x) _ (unlicensedFuelTax_cases c.label x)
  | .fuelPenaltyContest x => ByText.fromRule .fuelPenaltyContest
      (ReturnsAndCollectionLaw.resolve (fuelPenaltyContestRule c.label) x) _ (fuelPenaltyContest_cases c.label x)
  | .divertedFuelOffense x => ByText.fromRule .divertedFuelOffense
      (ReturnsAndCollectionLaw.resolve (divertedFuelOffenseRule c.label) x) _ (divertedFuelOffense_cases c.label x)
  | .falseFilingOffenses x => ByText.fromRule .falseFilingOffenses
      (ReturnsAndCollectionLaw.resolve (falseFilingOffensesRule c.label) x) _ (falseFilingOffenses_cases c.label x)
  | .ordinaryMotorViolation x => ByText.fromRule .ordinaryMotorViolation
      (ReturnsAndCollectionLaw.resolve (ordinaryMotorViolationRule c.label) x) _ (ordinaryMotorViolation_cases c.label x)
  | .stateFuelRates x => ByText.fromRule .stateFuelRates
      (ReturnsAndCollectionLaw.resolve (stateFuelRatesRule c.label) x) _ (stateFuelRates_cases c.label x)
  | .interstateDieselAccounts x => ByText.fromRule .interstateDieselAccounts
      (ReturnsAndCollectionLaw.resolve (interstateDieselAccountsRule c.label) x) _ (interstateDieselAccounts_cases c.label x)
  | .dieselPriceSeries x => ByText.fromRule .dieselPriceSeries
      (ReturnsAndCollectionLaw.resolve (dieselPriceSeriesRule c.label) x) _ (dieselPriceSeries_cases c.label x)
  | .fuelFourDayEntry x => ByText.fromRule .fuelFourDayEntry
      (ReturnsAndCollectionLaw.resolve (fuelFourDayEntryRule c.label) x) _ (fuelFourDayEntry_cases c.label x)
  | .reciprocalFuelAgreements x => ByText.fromRule .reciprocalFuelAgreements
      (ReturnsAndCollectionLaw.resolve (reciprocalFuelAgreementsRule c.label) x) _ (reciprocalFuelAgreements_cases c.label x)
  | .iftaFuelPowers x => ByText.fromRule .iftaFuelPowers
      (ReturnsAndCollectionLaw.resolve (iftaFuelPowersRule c.label) x) _ (iftaFuelPowers_cases c.label x)
  | .iftaFuelDecals x => ByText.fromRule .iftaFuelDecals
      (ReturnsAndCollectionLaw.resolve (iftaFuelDecalsRule c.label) x) _ (iftaFuelDecals_cases c.label x)
  | .iftaInformation x => ByText.fromRule .iftaInformation
      (ReturnsAndCollectionLaw.resolve (iftaInformationRule c.label) x) _ (iftaInformation_cases c.label x)
  | .alternativeFuelAnnual x => ByText.fromRule .alternativeFuelAnnual
      (ReturnsAndCollectionLaw.resolve (alternativeFuelAnnualRule c.label) x) _ (alternativeFuelAnnual_cases c.label x)
  | .coveredUseFuels x => ByText.fromRule .coveredUseFuels
      (ReturnsAndCollectionLaw.resolve (coveredUseFuelsRule c.label) x) _ (coveredUseFuels_cases c.label x)
  | .alternativeRoads x => ByText.fromRule .alternativeRoads
      (ReturnsAndCollectionLaw.resolve (alternativeRoadsRule c.label) x) _ (alternativeRoads_cases c.label x)
  | .farmConstructionUse x => ByText.fromRule .farmConstructionUse
      (ReturnsAndCollectionLaw.resolve (farmConstructionUseRule c.label) x) _ (farmConstructionUse_cases c.label x)
  | .federalRoadFuel x => ByText.fromRule .federalRoadFuel
      (ReturnsAndCollectionLaw.resolve (federalRoadFuelRule c.label) x) _ (federalRoadFuel_cases c.label x)
  | .aircraftJetUsers x => ByText.fromRule .aircraftJetUsers
      (ReturnsAndCollectionLaw.resolve (aircraftJetUsersRule c.label) x) _ (aircraftJetUsers_cases c.label x)
  | .generalUseFuel x => ByText.fromRule .generalUseFuel
      (ReturnsAndCollectionLaw.resolve (generalUseFuelRule c.label) x) _ (generalUseFuel_cases c.label x)
  | .specificUseFuel x => ByText.fromRule .specificUseFuel
      (ReturnsAndCollectionLaw.resolve (specificUseFuelRule c.label) x) _ (specificUseFuel_cases c.label x)
  | .useFuelQuarterly x => ByText.fromRule .useFuelQuarterly
      (ReturnsAndCollectionLaw.resolve (useFuelQuarterlyRule c.label) x) _ (useFuelQuarterly_cases c.label x)
  | .vendorUseCollections x => ByText.fromRule .vendorUseCollections
      (ReturnsAndCollectionLaw.resolve (vendorUseCollectionsRule c.label) x) _ (vendorUseCollections_cases c.label x)
  | .publicFuelTransfer x => ByText.fromRule .publicFuelTransfer
      (ReturnsAndCollectionLaw.resolve (publicFuelTransferRule c.label) x) _ (publicFuelTransfer_cases c.label x)
  | .formerFuelVendor x => ByText.fromRule .formerFuelVendor
      (ReturnsAndCollectionLaw.resolve (formerFuelVendorRule c.label) x) _ (formerFuelVendor_cases c.label x)
  | .useRefundFund x => ByText.fromRule .useRefundFund
      (ReturnsAndCollectionLaw.resolve (useRefundFundRule c.label) x) _ (useRefundFund_cases c.label x)
  | .pteEntityDefinition x => ByText.fromRule .pteEntityDefinition
      (ReturnsAndCollectionLaw.resolve (pteEntityDefinitionRule c.label) x) _ (pteEntityDefinition_cases c.label x)
  | .pteElectiveIncome x => ByText.fromRule .pteElectiveIncome
      (ReturnsAndCollectionLaw.resolve (pteElectiveIncomeRule c.label) x) _ (pteElectiveIncome_cases c.label x)
  | .pteEntityInstallments x => ByText.fromRule .pteEntityInstallments
      (ReturnsAndCollectionLaw.resolve (pteEntityInstallmentsRule c.label) x) _ (pteEntityInstallments_cases c.label x)
  | .pteStatutoryWindows x => ByText.fromRule .pteStatutoryWindows
      (ReturnsAndCollectionLaw.resolve (pteStatutoryWindowsRule c.label) x) _ (pteStatutoryWindows_cases c.label x)
  | .dmvReferredCharges x => ByText.fromRule .dmvReferredCharges
      (ReturnsAndCollectionLaw.resolve (dmvReferredChargesRule c.label) x) _ (dmvReferredCharges_cases c.label x)
  | .criminalCourtReferrals x => ByText.fromRule .criminalCourtReferrals
      (ReturnsAndCollectionLaw.resolve (criminalCourtReferralsRule c.label) x) _ (criminalCourtReferrals_cases c.label x)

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
end TaxLaw.StateProcedureRegionalRecordAccessLaw

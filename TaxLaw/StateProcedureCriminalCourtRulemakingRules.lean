import TaxLaw.CaliforniaAdministrativeAuthority
import TaxLaw.CaliforniaFilingPenalties
import TaxLaw.CaliforniaIncomePenalties
import TaxLaw.CaliforniaReferredCollections
import TaxLaw.CaliforniaReturnDisclosures
import TaxLaw.CaliforniaReturnsAndFunds
import TaxLaw.CaliforniaTaxAmnesties
import TaxLaw.CaliforniaVoluntaryAndForeignReports
import TaxLaw.CaliforniaWarrantSafeguards
import TaxLaw.StateProcedureCriminalCourtRulemakingTexts
namespace TaxLaw.StateProcedureCriminalCourtRulemakingLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | criminalCourtRulemaking (facts : CriminalCourtRulemakingQuestion)
  | courtCollectionAccounts (facts : CourtCollectionAccountsQuestion)
  | calSaversPenalties (facts : CalSaversPenaltiesQuestion)
  | businessGrantRepayment (facts : BusinessGrantRepaymentQuestion)
  | competesAdministration (facts : CompetesAdministrationQuestion)
  | warrantSaleRestrictions (facts : WarrantSaleRestrictionsQuestion)
  | institutionDataExchange (facts : InstitutionDataExchangeQuestion)
  | incomeRecordDefinitions (facts : IncomeRecordDefinitionsQuestion)
  | incomeRecordsInProceedings (facts : IncomeRecordsInProceedingsQuestion)
  | supplyChainDisclosure (facts : SupplyChainDisclosureQuestion)
  | targetedLocationRecords (facts : TargetedLocationRecordsQuestion)
  | meansVerificationRecords (facts : MeansVerificationRecordsQuestion)
  | benefitTaxInformation (facts : BenefitTaxInformationQuestion)
  | taxAdministrationExchange (facts : TaxAdministrationExchangeQuestion)
  | publicAssistanceData (facts : PublicAssistanceDataQuestion)
  | controllerBusinessInformation (facts : ControllerBusinessInformationQuestion)
  | reliefPaymentInformation (facts : ReliefPaymentInformationQuestion)
  | publicAndPrivateReturnAccess (facts : PublicAndPrivateReturnAccessQuestion)
  | highIncomeStatistics (facts : HighIncomeStatisticsQuestion)
  | rulemakingAndReports (facts : RulemakingAndReportsQuestion)
  | subpoenasAndContacts (facts : SubpoenasAndContactsQuestion)
  | fiduciaryAndRetirementRecords (facts : FiduciaryAndRetirementRecordsQuestion)
  | professionalSanctions (facts : ProfessionalSanctionsQuestion)
  | licenseAndPublicationCosts (facts : LicenseAndPublicationCostsQuestion)
  | debtCollectionSequence (facts : DebtCollectionSequenceQuestion)
  | sameYearRefundAction (facts : SameYearRefundActionQuestion)
  | stateIncomeForms (facts : StateIncomeFormsQuestion)
  | calFileOutreach (facts : CalFileOutreachQuestion)
  | specialTaxServiceCharges (facts : SpecialTaxServiceChargesQuestion)
  | behavioralHealthAnnualTransfer (facts : BehavioralHealthAnnualTransferQuestion)
  | refundAndCorporationFunds (facts : RefundAndCorporationFundsQuestion)
  | incomeCriminalGrounds (facts : IncomeCriminalGroundsQuestion)
  | collectorAndRefundOffenses (facts : CollectorAndRefundOffensesQuestion)
  | taxTrialsAndImmunities (facts : TaxTrialsAndImmunitiesQuestion)
  | applicationsForAmnesty (facts : ApplicationsForAmnestyQuestion)
  | amnestyInterestCharges (facts : AmnestyInterestChargesQuestion)
  | voluntaryCorrection (facts : VoluntaryCorrectionQuestion)
  | avoidancePeriodsAndCharges (facts : AvoidancePeriodsAndChargesQuestion)
  | challengesToStatePenalties (facts : ChallengesToStatePenaltiesQuestion)
  | statePreparerPenalties (facts : StatePreparerPenaltiesQuestion)
  | stateReportingPenalties (facts : StateReportingPenaltiesQuestion)
  | valuationAndCharityPenalties (facts : ValuationAndCharityPenaltiesQuestion)
  | disclosureAuthorityAndDefaults (facts : DisclosureAuthorityAndDefaultsQuestion)
  | internationalInformationPenalties (facts : InternationalInformationPenaltiesQuestion)
  | unitaryBusinessRecords (facts : UnitaryBusinessRecordsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | criminalCourtRulemaking (v : Judgments Effect)
  | courtCollectionAccounts (v : Judgments DistributionEffect)
  | calSaversPenalties (v : Judgments Effect)
  | businessGrantRepayment (v : Judgments Effect)
  | competesAdministration (v : Judgments Effect)
  | warrantSaleRestrictions (v : Judgments Effect)
  | institutionDataExchange (v : Judgments Effect)
  | incomeRecordDefinitions (v : Judgments Effect)
  | incomeRecordsInProceedings (v : Judgments Effect)
  | supplyChainDisclosure (v : Judgments Effect)
  | targetedLocationRecords (v : Judgments Effect)
  | meansVerificationRecords (v : Judgments DisclosureAnswer)
  | benefitTaxInformation (v : Judgments Effect)
  | taxAdministrationExchange (v : Judgments Effect)
  | publicAssistanceData (v : Judgments Effect)
  | controllerBusinessInformation (v : Judgments Effect)
  | reliefPaymentInformation (v : Judgments Effect)
  | publicAndPrivateReturnAccess (v : Judgments Effect)
  | highIncomeStatistics (v : Judgments DisclosureAnswer)
  | rulemakingAndReports (v : Judgments Effect)
  | subpoenasAndContacts (v : Judgments Effect)
  | fiduciaryAndRetirementRecords (v : Judgments Effect)
  | professionalSanctions (v : Judgments Effect)
  | licenseAndPublicationCosts (v : Judgments Effect)
  | debtCollectionSequence (v : Judgments Effect)
  | sameYearRefundAction (v : Judgments Effect)
  | stateIncomeForms (v : Judgments Effect)
  | calFileOutreach (v : Judgments DisclosureAnswer)
  | specialTaxServiceCharges (v : Judgments Effect)
  | behavioralHealthAnnualTransfer (v : Judgments RegionalEffect)
  | refundAndCorporationFunds (v : Judgments Effect)
  | incomeCriminalGrounds (v : Judgments Effect)
  | collectorAndRefundOffenses (v : Judgments Effect)
  | taxTrialsAndImmunities (v : Judgments Effect)
  | applicationsForAmnesty (v : Judgments Effect)
  | amnestyInterestCharges (v : Judgments Effect)
  | voluntaryCorrection (v : Judgments Effect)
  | avoidancePeriodsAndCharges (v : Judgments Effect)
  | challengesToStatePenalties (v : Judgments Effect)
  | statePreparerPenalties (v : Judgments Effect)
  | stateReportingPenalties (v : Judgments Effect)
  | valuationAndCharityPenalties (v : Judgments Effect)
  | disclosureAuthorityAndDefaults (v : Judgments Effect)
  | internationalInformationPenalties (v : Judgments Effect)
  | unitaryBusinessRecords (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .criminalCourtRulemaking x => ByText.fromRule .criminalCourtRulemaking
      (ReturnsAndCollectionLaw.resolve (criminalCourtRulemakingRule c.label) x) _ (criminalCourtRulemaking_cases c.label x)
  | .courtCollectionAccounts x => ByText.fromRule .courtCollectionAccounts
      (ReturnsAndCollectionLaw.resolve (courtCollectionAccountsRule c.label) x) _ (courtCollectionAccounts_cases c.label x)
  | .calSaversPenalties x => ByText.fromRule .calSaversPenalties
      (ReturnsAndCollectionLaw.resolve (calSaversPenaltiesRule c.label) x) _ (calSaversPenalties_cases c.label x)
  | .businessGrantRepayment x => ByText.fromRule .businessGrantRepayment
      (ReturnsAndCollectionLaw.resolve (businessGrantRepaymentRule c.label) x) _ (businessGrantRepayment_cases c.label x)
  | .competesAdministration x => ByText.fromRule .competesAdministration
      (ReturnsAndCollectionLaw.resolve (competesAdministrationRule c.label) x) _ (competesAdministration_cases c.label x)
  | .warrantSaleRestrictions x => ByText.fromRule .warrantSaleRestrictions
      (ReturnsAndCollectionLaw.resolve (warrantSaleRestrictionsRule c.label) x) _ (warrantSaleRestrictions_cases c.label x)
  | .institutionDataExchange x => ByText.fromRule .institutionDataExchange
      (ReturnsAndCollectionLaw.resolve (institutionDataExchangeRule c.label) x) _ (institutionDataExchange_cases c.label x)
  | .incomeRecordDefinitions x => ByText.fromRule .incomeRecordDefinitions
      (ReturnsAndCollectionLaw.resolve (incomeRecordDefinitionsRule c.label) x) _ (incomeRecordDefinitions_cases c.label x)
  | .incomeRecordsInProceedings x => ByText.fromRule .incomeRecordsInProceedings
      (ReturnsAndCollectionLaw.resolve (incomeRecordsInProceedingsRule c.label) x) _ (incomeRecordsInProceedings_cases c.label x)
  | .supplyChainDisclosure x => ByText.fromRule .supplyChainDisclosure
      (ReturnsAndCollectionLaw.resolve (supplyChainDisclosureRule c.label) x) _ (supplyChainDisclosure_cases c.label x)
  | .targetedLocationRecords x => ByText.fromRule .targetedLocationRecords
      (ReturnsAndCollectionLaw.resolve (targetedLocationRecordsRule c.label) x) _ (targetedLocationRecords_cases c.label x)
  | .meansVerificationRecords x => ByText.fromRule .meansVerificationRecords
      (ReturnsAndCollectionLaw.resolve (meansVerificationRecordsRule c.label) x) _ (meansVerificationRecords_cases c.label x)
  | .benefitTaxInformation x => ByText.fromRule .benefitTaxInformation
      (ReturnsAndCollectionLaw.resolve (benefitTaxInformationRule c.label) x) _ (benefitTaxInformation_cases c.label x)
  | .taxAdministrationExchange x => ByText.fromRule .taxAdministrationExchange
      (ReturnsAndCollectionLaw.resolve (taxAdministrationExchangeRule c.label) x) _ (taxAdministrationExchange_cases c.label x)
  | .publicAssistanceData x => ByText.fromRule .publicAssistanceData
      (ReturnsAndCollectionLaw.resolve (publicAssistanceDataRule c.label) x) _ (publicAssistanceData_cases c.label x)
  | .controllerBusinessInformation x => ByText.fromRule .controllerBusinessInformation
      (ReturnsAndCollectionLaw.resolve (controllerBusinessInformationRule c.label) x) _ (controllerBusinessInformation_cases c.label x)
  | .reliefPaymentInformation x => ByText.fromRule .reliefPaymentInformation
      (ReturnsAndCollectionLaw.resolve (reliefPaymentInformationRule c.label) x) _ (reliefPaymentInformation_cases c.label x)
  | .publicAndPrivateReturnAccess x => ByText.fromRule .publicAndPrivateReturnAccess
      (ReturnsAndCollectionLaw.resolve (publicAndPrivateReturnAccessRule c.label) x) _ (publicAndPrivateReturnAccess_cases c.label x)
  | .highIncomeStatistics x => ByText.fromRule .highIncomeStatistics
      (ReturnsAndCollectionLaw.resolve (highIncomeStatisticsRule c.label) x) _ (highIncomeStatistics_cases c.label x)
  | .rulemakingAndReports x => ByText.fromRule .rulemakingAndReports
      (ReturnsAndCollectionLaw.resolve (rulemakingAndReportsRule c.label) x) _ (rulemakingAndReports_cases c.label x)
  | .subpoenasAndContacts x => ByText.fromRule .subpoenasAndContacts
      (ReturnsAndCollectionLaw.resolve (subpoenasAndContactsRule c.label) x) _ (subpoenasAndContacts_cases c.label x)
  | .fiduciaryAndRetirementRecords x => ByText.fromRule .fiduciaryAndRetirementRecords
      (ReturnsAndCollectionLaw.resolve (fiduciaryAndRetirementRecordsRule c.label) x) _ (fiduciaryAndRetirementRecords_cases c.label x)
  | .professionalSanctions x => ByText.fromRule .professionalSanctions
      (ReturnsAndCollectionLaw.resolve (professionalSanctionsRule c.label) x) _ (professionalSanctions_cases c.label x)
  | .licenseAndPublicationCosts x => ByText.fromRule .licenseAndPublicationCosts
      (ReturnsAndCollectionLaw.resolve (licenseAndPublicationCostsRule c.label) x) _ (licenseAndPublicationCosts_cases c.label x)
  | .debtCollectionSequence x => ByText.fromRule .debtCollectionSequence
      (ReturnsAndCollectionLaw.resolve (debtCollectionSequenceRule c.label) x) _ (debtCollectionSequence_cases c.label x)
  | .sameYearRefundAction x => ByText.fromRule .sameYearRefundAction
      (ReturnsAndCollectionLaw.resolve (sameYearRefundActionRule c.label) x) _ (sameYearRefundAction_cases c.label x)
  | .stateIncomeForms x => ByText.fromRule .stateIncomeForms
      (ReturnsAndCollectionLaw.resolve (stateIncomeFormsRule c.label) x) _ (stateIncomeForms_cases c.label x)
  | .calFileOutreach x => ByText.fromRule .calFileOutreach
      (ReturnsAndCollectionLaw.resolve (calFileOutreachRule c.label) x) _ (calFileOutreach_cases c.label x)
  | .specialTaxServiceCharges x => ByText.fromRule .specialTaxServiceCharges
      (ReturnsAndCollectionLaw.resolve (specialTaxServiceChargesRule c.label) x) _ (specialTaxServiceCharges_cases c.label x)
  | .behavioralHealthAnnualTransfer x => ByText.fromRule .behavioralHealthAnnualTransfer
      (ReturnsAndCollectionLaw.resolve (behavioralHealthAnnualTransferRule c.label) x) _ (behavioralHealthAnnualTransfer_cases c.label x)
  | .refundAndCorporationFunds x => ByText.fromRule .refundAndCorporationFunds
      (ReturnsAndCollectionLaw.resolve (refundAndCorporationFundsRule c.label) x) _ (refundAndCorporationFunds_cases c.label x)
  | .incomeCriminalGrounds x => ByText.fromRule .incomeCriminalGrounds
      (ReturnsAndCollectionLaw.resolve (incomeCriminalGroundsRule c.label) x) _ (incomeCriminalGrounds_cases c.label x)
  | .collectorAndRefundOffenses x => ByText.fromRule .collectorAndRefundOffenses
      (ReturnsAndCollectionLaw.resolve (collectorAndRefundOffensesRule c.label) x) _ (collectorAndRefundOffenses_cases c.label x)
  | .taxTrialsAndImmunities x => ByText.fromRule .taxTrialsAndImmunities
      (ReturnsAndCollectionLaw.resolve (taxTrialsAndImmunitiesRule c.label) x) _ (taxTrialsAndImmunities_cases c.label x)
  | .applicationsForAmnesty x => ByText.fromRule .applicationsForAmnesty
      (ReturnsAndCollectionLaw.resolve (applicationsForAmnestyRule c.label) x) _ (applicationsForAmnesty_cases c.label x)
  | .amnestyInterestCharges x => ByText.fromRule .amnestyInterestCharges
      (ReturnsAndCollectionLaw.resolve (amnestyInterestChargesRule c.label) x) _ (amnestyInterestCharges_cases c.label x)
  | .voluntaryCorrection x => ByText.fromRule .voluntaryCorrection
      (ReturnsAndCollectionLaw.resolve (voluntaryCorrectionRule c.label) x) _ (voluntaryCorrection_cases c.label x)
  | .avoidancePeriodsAndCharges x => ByText.fromRule .avoidancePeriodsAndCharges
      (ReturnsAndCollectionLaw.resolve (avoidancePeriodsAndChargesRule c.label) x) _ (avoidancePeriodsAndCharges_cases c.label x)
  | .challengesToStatePenalties x => ByText.fromRule .challengesToStatePenalties
      (ReturnsAndCollectionLaw.resolve (challengesToStatePenaltiesRule c.label) x) _ (challengesToStatePenalties_cases c.label x)
  | .statePreparerPenalties x => ByText.fromRule .statePreparerPenalties
      (ReturnsAndCollectionLaw.resolve (statePreparerPenaltiesRule c.label) x) _ (statePreparerPenalties_cases c.label x)
  | .stateReportingPenalties x => ByText.fromRule .stateReportingPenalties
      (ReturnsAndCollectionLaw.resolve (stateReportingPenaltiesRule c.label) x) _ (stateReportingPenalties_cases c.label x)
  | .valuationAndCharityPenalties x => ByText.fromRule .valuationAndCharityPenalties
      (ReturnsAndCollectionLaw.resolve (valuationAndCharityPenaltiesRule c.label) x) _ (valuationAndCharityPenalties_cases c.label x)
  | .disclosureAuthorityAndDefaults x => ByText.fromRule .disclosureAuthorityAndDefaults
      (ReturnsAndCollectionLaw.resolve (disclosureAuthorityAndDefaultsRule c.label) x) _ (disclosureAuthorityAndDefaults_cases c.label x)
  | .internationalInformationPenalties x => ByText.fromRule .internationalInformationPenalties
      (ReturnsAndCollectionLaw.resolve (internationalInformationPenaltiesRule c.label) x) _ (internationalInformationPenalties_cases c.label x)
  | .unitaryBusinessRecords x => ByText.fromRule .unitaryBusinessRecords
      (ReturnsAndCollectionLaw.resolve (unitaryBusinessRecordsRule c.label) x) _ (unitaryBusinessRecords_cases c.label x)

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
end TaxLaw.StateProcedureCriminalCourtRulemakingLaw

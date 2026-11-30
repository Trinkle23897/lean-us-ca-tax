import TaxLaw.StateProcedureCriminalCourtRulemakingRules
namespace TaxLaw.StateProcedureCriminalCourtRulemakingLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def criminalCourtRulemakingCode : CriminalCourtRulemakingQuestion → Code
  | .ca19281 .. => .ca19281

theorem criminalCourtRulemaking_every_paragraph (x : CriminalCourtRulemakingQuestion) :
    coveredRows (criminalCourtRulemakingPlan x) (criminalCourtRulemakingCode x).words ∧
    consequence ⟨criminalCourtRulemakingCode x,some true,.criminalCourtRulemaking x⟩ = .effect (.criminalCourtRulemaking (decidePlan (criminalCourtRulemakingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def courtCollectionAccountsCode : CourtCollectionAccountsQuestion → Code
  | .ca19282 .. => .ca19282

theorem courtCollectionAccounts_every_paragraph (x : CourtCollectionAccountsQuestion) :
    coveredRows (courtCollectionAccountsPlan x) (courtCollectionAccountsCode x).words ∧
    consequence ⟨courtCollectionAccountsCode x,some true,.courtCollectionAccounts x⟩ = .effect (.courtCollectionAccounts (decidePlan (courtCollectionAccountsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def calSaversPenaltiesCode : CalSaversPenaltiesQuestion → Code
  | .ca19285 .. => .ca19285
  | .ca19286 .. => .ca19286
  | .ca19287 .. => .ca19287
  | .ca19288 .. => .ca19288

theorem calSaversPenalties_every_paragraph (x : CalSaversPenaltiesQuestion) :
    coveredRows (calSaversPenaltiesPlan x) (calSaversPenaltiesCode x).words ∧
    consequence ⟨calSaversPenaltiesCode x,some true,.calSaversPenalties x⟩ = .effect (.calSaversPenalties (decidePlan (calSaversPenaltiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def businessGrantRepaymentCode : BusinessGrantRepaymentQuestion → Code
  | .ca19294 .. => .ca19294
  | .ca19295x1 .. => .ca19295x1
  | .ca19296 .. => .ca19296
  | .ca19297 .. => .ca19297

theorem businessGrantRepayment_every_paragraph (x : BusinessGrantRepaymentQuestion) :
    coveredRows (businessGrantRepaymentPlan x) (businessGrantRepaymentCode x).words ∧
    consequence ⟨businessGrantRepaymentCode x,some true,.businessGrantRepayment x⟩ = .effect (.businessGrantRepayment (decidePlan (businessGrantRepaymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def competesAdministrationCode : CompetesAdministrationQuestion → Code
  | .ca19298 .. => .ca19298

theorem competesAdministration_every_paragraph (x : CompetesAdministrationQuestion) :
    coveredRows (competesAdministrationPlan x) (competesAdministrationCode x).words ∧
    consequence ⟨competesAdministrationCode x,some true,.competesAdministration x⟩ = .effect (.competesAdministration (decidePlan (competesAdministrationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def warrantSaleRestrictionsCode : WarrantSaleRestrictionsQuestion → Code
  | .ca19236 .. => .ca19236

theorem warrantSaleRestrictions_every_paragraph (x : WarrantSaleRestrictionsQuestion) :
    coveredRows (warrantSaleRestrictionsPlan x) (warrantSaleRestrictionsCode x).words ∧
    consequence ⟨warrantSaleRestrictionsCode x,some true,.warrantSaleRestrictions x⟩ = .effect (.warrantSaleRestrictions (decidePlan (warrantSaleRestrictionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def institutionDataExchangeCode : InstitutionDataExchangeQuestion → Code
  | .ca19266 .. => .ca19266

theorem institutionDataExchange_every_paragraph (x : InstitutionDataExchangeQuestion) :
    coveredRows (institutionDataExchangePlan x) (institutionDataExchangeCode x).words ∧
    consequence ⟨institutionDataExchangeCode x,some true,.institutionDataExchange x⟩ = .effect (.institutionDataExchange (decidePlan (institutionDataExchangePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeRecordDefinitionsCode : IncomeRecordDefinitionsQuestion → Code
  | .ca19549 .. => .ca19549
  | .ca19543 .. => .ca19543
  | .ca19542x1 .. => .ca19542x1

theorem incomeRecordDefinitions_every_paragraph (x : IncomeRecordDefinitionsQuestion) :
    coveredRows (incomeRecordDefinitionsPlan x) (incomeRecordDefinitionsCode x).words ∧
    consequence ⟨incomeRecordDefinitionsCode x,some true,.incomeRecordDefinitions x⟩ = .effect (.incomeRecordDefinitions (decidePlan (incomeRecordDefinitionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeRecordsInProceedingsCode : IncomeRecordsInProceedingsQuestion → Code
  | .ca19545 .. => .ca19545
  | .ca19547 .. => .ca19547
  | .ca19556 .. => .ca19556

theorem incomeRecordsInProceedings_every_paragraph (x : IncomeRecordsInProceedingsQuestion) :
    coveredRows (incomeRecordsInProceedingsPlan x) (incomeRecordsInProceedingsCode x).words ∧
    consequence ⟨incomeRecordsInProceedingsCode x,some true,.incomeRecordsInProceedings x⟩ = .effect (.incomeRecordsInProceedings (decidePlan (incomeRecordsInProceedingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def supplyChainDisclosureCode : SupplyChainDisclosureQuestion → Code
  | .ca19547x5 .. => .ca19547x5

theorem supplyChainDisclosure_every_paragraph (x : SupplyChainDisclosureQuestion) :
    coveredRows (supplyChainDisclosurePlan x) (supplyChainDisclosureCode x).words ∧
    consequence ⟨supplyChainDisclosureCode x,some true,.supplyChainDisclosure x⟩ = .effect (.supplyChainDisclosure (decidePlan (supplyChainDisclosurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def targetedLocationRecordsCode : TargetedLocationRecordsQuestion → Code
  | .ca19548 .. => .ca19548
  | .ca19550 .. => .ca19550
  | .ca19558 .. => .ca19558

theorem targetedLocationRecords_every_paragraph (x : TargetedLocationRecordsQuestion) :
    coveredRows (targetedLocationRecordsPlan x) (targetedLocationRecordsCode x).words ∧
    consequence ⟨targetedLocationRecordsCode x,some true,.targetedLocationRecords x⟩ = .effect (.targetedLocationRecords (decidePlan (targetedLocationRecordsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def meansVerificationRecordsCode : MeansVerificationRecordsQuestion → Code
  | .ca19548x2 .. => .ca19548x2
  | .ca19548x3 .. => .ca19548x3
  | .ca19551x6 .. => .ca19551x6

theorem meansVerificationRecords_every_paragraph (x : MeansVerificationRecordsQuestion) :
    coveredRows (meansVerificationRecordsPlan x) (meansVerificationRecordsCode x).words ∧
    consequence ⟨meansVerificationRecordsCode x,some true,.meansVerificationRecords x⟩ = .effect (.meansVerificationRecords (decidePlan (meansVerificationRecordsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def benefitTaxInformationCode : BenefitTaxInformationQuestion → Code
  | .ca19548x5 .. => .ca19548x5
  | .ca19551x2 .. => .ca19551x2
  | .ca19551x4 .. => .ca19551x4
  | .ca19548x8 .. => .ca19548x8
  | .ca19548x9 .. => .ca19548x9

theorem benefitTaxInformation_every_paragraph (x : BenefitTaxInformationQuestion) :
    coveredRows (benefitTaxInformationPlan x) (benefitTaxInformationCode x).words ∧
    consequence ⟨benefitTaxInformationCode x,some true,.benefitTaxInformation x⟩ = .effect (.benefitTaxInformation (decidePlan (benefitTaxInformationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxAdministrationExchangeCode : TaxAdministrationExchangeQuestion → Code
  | .ca19551 .. => .ca19551
  | .ca19551x1 .. => .ca19551x1
  | .ca19551x5 .. => .ca19551x5

theorem taxAdministrationExchange_every_paragraph (x : TaxAdministrationExchangeQuestion) :
    coveredRows (taxAdministrationExchangePlan x) (taxAdministrationExchangeCode x).words ∧
    consequence ⟨taxAdministrationExchangeCode x,some true,.taxAdministrationExchange x⟩ = .effect (.taxAdministrationExchange (decidePlan (taxAdministrationExchangePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicAssistanceDataCode : PublicAssistanceDataQuestion → Code
  | .ca19553 .. => .ca19553
  | .ca19555 .. => .ca19555
  | .ca19557 .. => .ca19557

theorem publicAssistanceData_every_paragraph (x : PublicAssistanceDataQuestion) :
    coveredRows (publicAssistanceDataPlan x) (publicAssistanceDataCode x).words ∧
    consequence ⟨publicAssistanceDataCode x,some true,.publicAssistanceData x⟩ = .effect (.publicAssistanceData (decidePlan (publicAssistanceDataPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def controllerBusinessInformationCode : ControllerBusinessInformationQuestion → Code
  | .ca19554 .. => .ca19554

theorem controllerBusinessInformation_every_paragraph (x : ControllerBusinessInformationQuestion) :
    coveredRows (controllerBusinessInformationPlan x) (controllerBusinessInformationCode x).words ∧
    consequence ⟨controllerBusinessInformationCode x,some true,.controllerBusinessInformation x⟩ = .effect (.controllerBusinessInformation (decidePlan (controllerBusinessInformationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def reliefPaymentInformationCode : ReliefPaymentInformationQuestion → Code
  | .ca19554x1 .. => .ca19554x1
  | .ca19554x2 .. => .ca19554x2

theorem reliefPaymentInformation_every_paragraph (x : ReliefPaymentInformationQuestion) :
    coveredRows (reliefPaymentInformationPlan x) (reliefPaymentInformationCode x).words ∧
    consequence ⟨reliefPaymentInformationCode x,some true,.reliefPaymentInformation x⟩ = .effect (.reliefPaymentInformation (decidePlan (reliefPaymentInformationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicAndPrivateReturnAccessCode : PublicAndPrivateReturnAccessQuestion → Code
  | .ca19560 .. => .ca19560
  | .ca19561 .. => .ca19561
  | .ca19565 .. => .ca19565

theorem publicAndPrivateReturnAccess_every_paragraph (x : PublicAndPrivateReturnAccessQuestion) :
    coveredRows (publicAndPrivateReturnAccessPlan x) (publicAndPrivateReturnAccessCode x).words ∧
    consequence ⟨publicAndPrivateReturnAccessCode x,some true,.publicAndPrivateReturnAccess x⟩ = .effect (.publicAndPrivateReturnAccess (decidePlan (publicAndPrivateReturnAccessPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def highIncomeStatisticsCode : HighIncomeStatisticsQuestion → Code
  | .ca19564 .. => .ca19564

theorem highIncomeStatistics_every_paragraph (x : HighIncomeStatisticsQuestion) :
    coveredRows (highIncomeStatisticsPlan x) (highIncomeStatisticsCode x).words ∧
    consequence ⟨highIncomeStatisticsCode x,some true,.highIncomeStatistics x⟩ = .effect (.highIncomeStatistics (decidePlan (highIncomeStatisticsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def rulemakingAndReportsCode : RulemakingAndReportsQuestion → Code
  | .ca19503 .. => .ca19503
  | .ca19522 .. => .ca19522

theorem rulemakingAndReports_every_paragraph (x : RulemakingAndReportsQuestion) :
    coveredRows (rulemakingAndReportsPlan x) (rulemakingAndReportsCode x).words ∧
    consequence ⟨rulemakingAndReportsCode x,some true,.rulemakingAndReports x⟩ = .effect (.rulemakingAndReports (decidePlan (rulemakingAndReportsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def subpoenasAndContactsCode : SubpoenasAndContactsQuestion → Code
  | .ca19504 .. => .ca19504
  | .ca19504x5 .. => .ca19504x5
  | .ca19504x7 .. => .ca19504x7

theorem subpoenasAndContacts_every_paragraph (x : SubpoenasAndContactsQuestion) :
    coveredRows (subpoenasAndContactsPlan x) (subpoenasAndContactsCode x).words ∧
    consequence ⟨subpoenasAndContactsCode x,some true,.subpoenasAndContacts x⟩ = .effect (.subpoenasAndContacts (decidePlan (subpoenasAndContactsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fiduciaryAndRetirementRecordsCode : FiduciaryAndRetirementRecordsQuestion → Code
  | .ca19517 .. => .ca19517
  | .ca19518 .. => .ca19518

theorem fiduciaryAndRetirementRecords_every_paragraph (x : FiduciaryAndRetirementRecordsQuestion) :
    coveredRows (fiduciaryAndRetirementRecordsPlan x) (fiduciaryAndRetirementRecordsCode x).words ∧
    consequence ⟨fiduciaryAndRetirementRecordsCode x,some true,.fiduciaryAndRetirementRecords x⟩ = .effect (.fiduciaryAndRetirementRecords (decidePlan (fiduciaryAndRetirementRecordsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def professionalSanctionsCode : ProfessionalSanctionsQuestion → Code
  | .ca19523 .. => .ca19523
  | .ca19523x5 .. => .ca19523x5

theorem professionalSanctions_every_paragraph (x : ProfessionalSanctionsQuestion) :
    coveredRows (professionalSanctionsPlan x) (professionalSanctionsCode x).words ∧
    consequence ⟨professionalSanctionsCode x,some true,.professionalSanctions x⟩ = .effect (.professionalSanctions (decidePlan (professionalSanctionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def licenseAndPublicationCostsCode : LicenseAndPublicationCostsQuestion → Code
  | .ca19528 .. => .ca19528
  | .ca19532 .. => .ca19532

theorem licenseAndPublicationCosts_every_paragraph (x : LicenseAndPublicationCostsQuestion) :
    coveredRows (licenseAndPublicationCostsPlan x) (licenseAndPublicationCostsCode x).words ∧
    consequence ⟨licenseAndPublicationCostsCode x,some true,.licenseAndPublicationCosts x⟩ = .effect (.licenseAndPublicationCosts (decidePlan (licenseAndPublicationCostsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def debtCollectionSequenceCode : DebtCollectionSequenceQuestion → Code
  | .ca19533 .. => .ca19533

theorem debtCollectionSequence_every_paragraph (x : DebtCollectionSequenceQuestion) :
    coveredRows (debtCollectionSequencePlan x) (debtCollectionSequenceCode x).words ∧
    consequence ⟨debtCollectionSequenceCode x,some true,.debtCollectionSequence x⟩ = .effect (.debtCollectionSequence (decidePlan (debtCollectionSequencePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def sameYearRefundActionCode : SameYearRefundActionQuestion → Code
  | .ca19802 .. => .ca19802

theorem sameYearRefundAction_every_paragraph (x : SameYearRefundActionQuestion) :
    coveredRows (sameYearRefundActionPlan x) (sameYearRefundActionCode x).words ∧
    consequence ⟨sameYearRefundActionCode x,some true,.sameYearRefundAction x⟩ = .effect (.sameYearRefundAction (decidePlan (sameYearRefundActionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateIncomeFormsCode : StateIncomeFormsQuestion → Code
  | .ca19582 .. => .ca19582
  | .ca19582x5 .. => .ca19582x5
  | .ca19585 .. => .ca19585

theorem stateIncomeForms_every_paragraph (x : StateIncomeFormsQuestion) :
    coveredRows (stateIncomeFormsPlan x) (stateIncomeFormsCode x).words ∧
    consequence ⟨stateIncomeFormsCode x,some true,.stateIncomeForms x⟩ = .effect (.stateIncomeForms (decidePlan (stateIncomeFormsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def calFileOutreachCode : CalFileOutreachQuestion → Code
  | .ca19586 .. => .ca19586

theorem calFileOutreach_every_paragraph (x : CalFileOutreachQuestion) :
    coveredRows (calFileOutreachPlan x) (calFileOutreachCode x).words ∧
    consequence ⟨calFileOutreachCode x,some true,.calFileOutreach x⟩ = .effect (.calFileOutreach (decidePlan (calFileOutreachPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specialTaxServiceChargesCode : SpecialTaxServiceChargesQuestion → Code
  | .ca19590 .. => .ca19590
  | .ca19591 .. => .ca19591

theorem specialTaxServiceCharges_every_paragraph (x : SpecialTaxServiceChargesQuestion) :
    coveredRows (specialTaxServiceChargesPlan x) (specialTaxServiceChargesCode x).words ∧
    consequence ⟨specialTaxServiceChargesCode x,some true,.specialTaxServiceCharges x⟩ = .effect (.specialTaxServiceCharges (decidePlan (specialTaxServiceChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def behavioralHealthAnnualTransferCode : BehavioralHealthAnnualTransferQuestion → Code
  | .ca19602x5 .. => .ca19602x5

theorem behavioralHealthAnnualTransfer_every_paragraph (x : BehavioralHealthAnnualTransferQuestion) :
    coveredRows (behavioralHealthAnnualTransferPlan x) (behavioralHealthAnnualTransferCode x).words ∧
    consequence ⟨behavioralHealthAnnualTransferCode x,some true,.behavioralHealthAnnualTransfer x⟩ = .effect (.behavioralHealthAnnualTransfer (decidePlan (behavioralHealthAnnualTransferPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundAndCorporationFundsCode : RefundAndCorporationFundsQuestion → Code
  | .ca19604 .. => .ca19604
  | .ca19611 .. => .ca19611

theorem refundAndCorporationFunds_every_paragraph (x : RefundAndCorporationFundsQuestion) :
    coveredRows (refundAndCorporationFundsPlan x) (refundAndCorporationFundsCode x).words ∧
    consequence ⟨refundAndCorporationFundsCode x,some true,.refundAndCorporationFunds x⟩ = .effect (.refundAndCorporationFunds (decidePlan (refundAndCorporationFundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeCriminalGroundsCode : IncomeCriminalGroundsQuestion → Code
  | .ca19701 .. => .ca19701
  | .ca19701x5 .. => .ca19701x5
  | .ca19705 .. => .ca19705

theorem incomeCriminalGrounds_every_paragraph (x : IncomeCriminalGroundsQuestion) :
    coveredRows (incomeCriminalGroundsPlan x) (incomeCriminalGroundsCode x).words ∧
    consequence ⟨incomeCriminalGroundsCode x,some true,.incomeCriminalGrounds x⟩ = .effect (.incomeCriminalGrounds (decidePlan (incomeCriminalGroundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def collectorAndRefundOffensesCode : CollectorAndRefundOffensesQuestion → Code
  | .ca19169 .. => .ca19169
  | .ca19712 .. => .ca19712
  | .ca19713 .. => .ca19713
  | .ca19720 .. => .ca19720
  | .ca19721 .. => .ca19721

theorem collectorAndRefundOffenses_every_paragraph (x : CollectorAndRefundOffensesQuestion) :
    coveredRows (collectorAndRefundOffensesPlan x) (collectorAndRefundOffensesCode x).words ∧
    consequence ⟨collectorAndRefundOffensesCode x,some true,.collectorAndRefundOffenses x⟩ = .effect (.collectorAndRefundOffenses (decidePlan (collectorAndRefundOffensesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxTrialsAndImmunitiesCode : TaxTrialsAndImmunitiesQuestion → Code
  | .ca19707 .. => .ca19707
  | .ca19715 .. => .ca19715
  | .ca19718 .. => .ca19718
  | .ca19719 .. => .ca19719

theorem taxTrialsAndImmunities_every_paragraph (x : TaxTrialsAndImmunitiesQuestion) :
    coveredRows (taxTrialsAndImmunitiesPlan x) (taxTrialsAndImmunitiesCode x).words ∧
    consequence ⟨taxTrialsAndImmunitiesCode x,some true,.taxTrialsAndImmunities x⟩ = .effect (.taxTrialsAndImmunities (decidePlan (taxTrialsAndImmunitiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def applicationsForAmnestyCode : ApplicationsForAmnestyQuestion → Code
  | .ca7072 .. => .ca7072
  | .ca7073 .. => .ca7073
  | .ca19732 .. => .ca19732
  | .ca19733 .. => .ca19733
  | .ca19735 .. => .ca19735
  | .ca19736 .. => .ca19736

theorem applicationsForAmnesty_every_paragraph (x : ApplicationsForAmnestyQuestion) :
    coveredRows (applicationsForAmnestyPlan x) (applicationsForAmnestyCode x).words ∧
    consequence ⟨applicationsForAmnestyCode x,some true,.applicationsForAmnesty x⟩ = .effect (.applicationsForAmnesty (decidePlan (applicationsForAmnestyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def amnestyInterestChargesCode : AmnestyInterestChargesQuestion → Code
  | .ca7074 .. => .ca7074
  | .ca19777x5 .. => .ca19777x5

theorem amnestyInterestCharges_every_paragraph (x : AmnestyInterestChargesQuestion) :
    coveredRows (amnestyInterestChargesPlan x) (amnestyInterestChargesCode x).words ∧
    consequence ⟨amnestyInterestChargesCode x,some true,.amnestyInterestCharges x⟩ = .effect (.amnestyInterestCharges (decidePlan (amnestyInterestChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def voluntaryCorrectionCode : VoluntaryCorrectionQuestion → Code
  | .ca19751 .. => .ca19751
  | .ca19761 .. => .ca19761
  | .ca19753 .. => .ca19753
  | .ca19763 .. => .ca19763
  | .ca19754 .. => .ca19754
  | .ca19764 .. => .ca19764
  | .ca19762 .. => .ca19762
  | .ca19752 .. => .ca19752

theorem voluntaryCorrection_every_paragraph (x : VoluntaryCorrectionQuestion) :
    coveredRows (voluntaryCorrectionPlan x) (voluntaryCorrectionCode x).words ∧
    consequence ⟨voluntaryCorrectionCode x,some true,.voluntaryCorrection x⟩ = .effect (.voluntaryCorrection (decidePlan (voluntaryCorrectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def avoidancePeriodsAndChargesCode : AvoidancePeriodsAndChargesQuestion → Code
  | .ca19755 .. => .ca19755
  | .ca19777 .. => .ca19777

theorem avoidancePeriodsAndCharges_every_paragraph (x : AvoidancePeriodsAndChargesQuestion) :
    coveredRows (avoidancePeriodsAndChargesPlan x) (avoidancePeriodsAndChargesCode x).words ∧
    consequence ⟨avoidancePeriodsAndChargesCode x,some true,.avoidancePeriodsAndCharges x⟩ = .effect (.avoidancePeriodsAndCharges (decidePlan (avoidancePeriodsAndChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def challengesToStatePenaltiesCode : ChallengesToStatePenaltiesQuestion → Code
  | .ca19161 .. => .ca19161
  | .ca19180 .. => .ca19180
  | .ca19187 .. => .ca19187

theorem challengesToStatePenalties_every_paragraph (x : ChallengesToStatePenaltiesQuestion) :
    coveredRows (challengesToStatePenaltiesPlan x) (challengesToStatePenaltiesCode x).words ∧
    consequence ⟨challengesToStatePenaltiesCode x,some true,.challengesToStatePenalties x⟩ = .effect (.challengesToStatePenalties (decidePlan (challengesToStatePenaltiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def statePreparerPenaltiesCode : StatePreparerPenaltiesQuestion → Code
  | .ca19166 .. => .ca19166
  | .ca19167 .. => .ca19167
  | .ca19168 .. => .ca19168
  | .ca19170 .. => .ca19170
  | .ca19171 .. => .ca19171

theorem statePreparerPenalties_every_paragraph (x : StatePreparerPenaltiesQuestion) :
    coveredRows (statePreparerPenaltiesPlan x) (statePreparerPenaltiesCode x).words ∧
    consequence ⟨statePreparerPenaltiesCode x,some true,.statePreparerPenalties x⟩ = .effect (.statePreparerPenalties (decidePlan (statePreparerPenaltiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateReportingPenaltiesCode : StateReportingPenaltiesQuestion → Code
  | .ca19175 .. => .ca19175
  | .ca19176 .. => .ca19176
  | .ca19183 .. => .ca19183
  | .ca19184 .. => .ca19184

theorem stateReportingPenalties_every_paragraph (x : StateReportingPenaltiesQuestion) :
    coveredRows (stateReportingPenaltiesPlan x) (stateReportingPenaltiesCode x).words ∧
    consequence ⟨stateReportingPenaltiesCode x,some true,.stateReportingPenalties x⟩ = .effect (.stateReportingPenalties (decidePlan (stateReportingPenaltiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def valuationAndCharityPenaltiesCode : ValuationAndCharityPenaltiesQuestion → Code
  | .ca19185 .. => .ca19185
  | .ca19186 .. => .ca19186

theorem valuationAndCharityPenalties_every_paragraph (x : ValuationAndCharityPenaltiesQuestion) :
    coveredRows (valuationAndCharityPenaltiesPlan x) (valuationAndCharityPenaltiesCode x).words ∧
    consequence ⟨valuationAndCharityPenaltiesCode x,some true,.valuationAndCharityPenalties x⟩ = .effect (.valuationAndCharityPenalties (decidePlan (valuationAndCharityPenaltiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def disclosureAuthorityAndDefaultsCode : DisclosureAuthorityAndDefaultsQuestion → Code
  | .ca19191 .. => .ca19191
  | .ca19192 .. => .ca19192
  | .ca19194 .. => .ca19194

theorem disclosureAuthorityAndDefaults_every_paragraph (x : DisclosureAuthorityAndDefaultsQuestion) :
    coveredRows (disclosureAuthorityAndDefaultsPlan x) (disclosureAuthorityAndDefaultsCode x).words ∧
    consequence ⟨disclosureAuthorityAndDefaultsCode x,some true,.disclosureAuthorityAndDefaults x⟩ = .effect (.disclosureAuthorityAndDefaults (decidePlan (disclosureAuthorityAndDefaultsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def internationalInformationPenaltiesCode : InternationalInformationPenaltiesQuestion → Code
  | .ca19141x2 .. => .ca19141x2
  | .ca19141x5 .. => .ca19141x5

theorem internationalInformationPenalties_every_paragraph (x : InternationalInformationPenaltiesQuestion) :
    coveredRows (internationalInformationPenaltiesPlan x) (internationalInformationPenaltiesCode x).words ∧
    consequence ⟨internationalInformationPenaltiesCode x,some true,.internationalInformationPenalties x⟩ = .effect (.internationalInformationPenalties (decidePlan (internationalInformationPenaltiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def unitaryBusinessRecordsCode : UnitaryBusinessRecordsQuestion → Code
  | .ca19141x6 .. => .ca19141x6

theorem unitaryBusinessRecords_every_paragraph (x : UnitaryBusinessRecordsQuestion) :
    coveredRows (unitaryBusinessRecordsPlan x) (unitaryBusinessRecordsCode x).words ∧
    consequence ⟨unitaryBusinessRecordsCode x,some true,.unitaryBusinessRecords x⟩ = .effect (.unitaryBusinessRecords (decidePlan (unitaryBusinessRecordsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca19281 => interpretationOf library criminalCourtRulemakingCode criminalCourtRulemakingPlan
      .criminalCourtRulemaking .criminalCourtRulemaking criminalCourtRulemaking_every_paragraph (.ca19281 ⟨false,true,2,3⟩)
  | .ca19282 => interpretationOf library courtCollectionAccountsCode courtCollectionAccountsPlan
      .courtCollectionAccounts .courtCollectionAccounts courtCollectionAccounts_every_paragraph (.ca19282 courtDistributionCase)
  | .ca19285 => interpretationOf library calSaversPenaltiesCode calSaversPenaltiesPlan
      .calSaversPenalties .calSaversPenalties calSaversPenalties_every_paragraph (.ca19285 employerAppealCase)
  | .ca19286 => interpretationOf library calSaversPenaltiesCode calSaversPenaltiesPlan
      .calSaversPenalties .calSaversPenalties calSaversPenalties_every_paragraph (.ca19286 employerAppealCase)
  | .ca19287 => interpretationOf library calSaversPenaltiesCode calSaversPenaltiesPlan
      .calSaversPenalties .calSaversPenalties calSaversPenalties_every_paragraph (.ca19287 employerAppealCase)
  | .ca19288 => interpretationOf library calSaversPenaltiesCode calSaversPenaltiesPlan
      .calSaversPenalties .calSaversPenalties calSaversPenalties_every_paragraph (.ca19288 employerAppealCase)
  | .ca19294 => interpretationOf library businessGrantRepaymentCode businessGrantRepaymentPlan
      .businessGrantRepayment .businessGrantRepayment businessGrantRepayment_every_paragraph (.ca19294 (grantProgramCase "19294"))
  | .ca19295x1 => interpretationOf library businessGrantRepaymentCode businessGrantRepaymentPlan
      .businessGrantRepayment .businessGrantRepayment businessGrantRepayment_every_paragraph (.ca19295x1 (grantProgramCase "19295.1"))
  | .ca19296 => interpretationOf library businessGrantRepaymentCode businessGrantRepaymentPlan
      .businessGrantRepayment .businessGrantRepayment businessGrantRepayment_every_paragraph (.ca19296 (grantProgramCase "19296"))
  | .ca19297 => interpretationOf library businessGrantRepaymentCode businessGrantRepaymentPlan
      .businessGrantRepayment .businessGrantRepayment businessGrantRepayment_every_paragraph (.ca19297 (grantProgramCase "19297"))
  | .ca19298 => interpretationOf library competesAdministrationCode competesAdministrationPlan
      .competesAdministration .competesAdministration competesAdministration_every_paragraph (.ca19298 ⟨true,true,true,true,true,true,false⟩)
  | .ca19236 => interpretationOf library warrantSaleRestrictionsCode warrantSaleRestrictionsPlan
      .warrantSaleRestrictions .warrantSaleRestrictions warrantSaleRestrictions_every_paragraph (.ca19236 residenceWarrant)
  | .ca19266 => interpretationOf library institutionDataExchangeCode institutionDataExchangePlan
      .institutionDataExchange .institutionDataExchange institutionDataExchange_every_paragraph (.ca19266 exchangeExample)
  | .ca19549 => interpretationOf library incomeRecordDefinitionsCode incomeRecordDefinitionsPlan
      .incomeRecordDefinitions .incomeRecordDefinitions incomeRecordDefinitions_every_paragraph (.ca19549 taxReportExample)
  | .ca19543 => interpretationOf library incomeRecordDefinitionsCode incomeRecordDefinitionsPlan
      .incomeRecordDefinitions .incomeRecordDefinitions incomeRecordDefinitions_every_paragraph (.ca19543 ⟨.taxDueDateOrUnpaidTax,true,false⟩)
  | .ca19542x1 => interpretationOf library incomeRecordDefinitionsCode incomeRecordDefinitionsPlan
      .incomeRecordDefinitions .incomeRecordDefinitions incomeRecordDefinitions_every_paragraph (.ca19542x1 ⟨true,.personalIncome,true,false,true,false,true,true⟩)
  | .ca19545 => interpretationOf library incomeRecordsInProceedingsCode incomeRecordsInProceedingsPlan
      .incomeRecordsInProceedings .incomeRecordsInProceedings incomeRecordsInProceedings_every_paragraph (.ca19545 (courtEvidenceCase true))
  | .ca19547 => interpretationOf library incomeRecordsInProceedingsCode incomeRecordsInProceedingsPlan
      .incomeRecordsInProceedings .incomeRecordsInProceedings incomeRecordsInProceedings_every_paragraph (.ca19547 (courtEvidenceCase false))
  | .ca19556 => interpretationOf library incomeRecordsInProceedingsCode incomeRecordsInProceedingsPlan
      .incomeRecordsInProceedings .incomeRecordsInProceedings incomeRecordsInProceedings_every_paragraph (.ca19556 personnelRecordsCase)
  | .ca19547x5 => interpretationOf library supplyChainDisclosureCode supplyChainDisclosurePlan
      .supplyChainDisclosure .supplyChainDisclosure supplyChainDisclosure_every_paragraph (.ca19547x5 retailerListCase)
  | .ca19548 => interpretationOf library targetedLocationRecordsCode targetedLocationRecordsPlan
      .targetedLocationRecords .targetedLocationRecords targetedLocationRecords_every_paragraph (.ca19548 parentServiceCase)
  | .ca19550 => interpretationOf library targetedLocationRecordsCode targetedLocationRecordsPlan
      .targetedLocationRecords .targetedLocationRecords targetedLocationRecords_every_paragraph (.ca19550 addressDemandCase)
  | .ca19558 => interpretationOf library targetedLocationRecordsCode targetedLocationRecordsPlan
      .targetedLocationRecords .targetedLocationRecords targetedLocationRecords_every_paragraph (.ca19558 pensionExchangeCase)
  | .ca19548x2 => interpretationOf library meansVerificationRecordsCode meansVerificationRecordsPlan
      .meansVerificationRecords .meansVerificationRecords meansVerificationRecords_every_paragraph (.ca19548x2 (meansTestExample "19548.2"))
  | .ca19548x3 => interpretationOf library meansVerificationRecordsCode meansVerificationRecordsPlan
      .meansVerificationRecords .meansVerificationRecords meansVerificationRecords_every_paragraph (.ca19548x3 (meansTestExample "19548.3"))
  | .ca19551x6 => interpretationOf library meansVerificationRecordsCode meansVerificationRecordsPlan
      .meansVerificationRecords .meansVerificationRecords meansVerificationRecords_every_paragraph (.ca19551x6 (meansTestExample "19551.6"))
  | .ca19548x5 => interpretationOf library benefitTaxInformationCode benefitTaxInformationPlan
      .benefitTaxInformation .benefitTaxInformation benefitTaxInformation_every_paragraph (.ca19548x5 (benefitDisclosureCase "19548.5"))
  | .ca19551x2 => interpretationOf library benefitTaxInformationCode benefitTaxInformationPlan
      .benefitTaxInformation .benefitTaxInformation benefitTaxInformation_every_paragraph (.ca19551x2 (benefitDisclosureCase "19551.2"))
  | .ca19551x4 => interpretationOf library benefitTaxInformationCode benefitTaxInformationPlan
      .benefitTaxInformation .benefitTaxInformation benefitTaxInformation_every_paragraph (.ca19551x4 (benefitDisclosureCase "19551.4"))
  | .ca19548x8 => interpretationOf library benefitTaxInformationCode benefitTaxInformationPlan
      .benefitTaxInformation .benefitTaxInformation benefitTaxInformation_every_paragraph (.ca19548x8 notificationExample)
  | .ca19548x9 => interpretationOf library benefitTaxInformationCode benefitTaxInformationPlan
      .benefitTaxInformation .benefitTaxInformation benefitTaxInformation_every_paragraph (.ca19548x9 notificationExample)
  | .ca19551 => interpretationOf library taxAdministrationExchangeCode taxAdministrationExchangePlan
      .taxAdministrationExchange .taxAdministrationExchange taxAdministrationExchange_every_paragraph (.ca19551 binationalDemand)
  | .ca19551x1 => interpretationOf library taxAdministrationExchangeCode taxAdministrationExchangePlan
      .taxAdministrationExchange .taxAdministrationExchange taxAdministrationExchange_every_paragraph (.ca19551x1 localTaxDataCase)
  | .ca19551x5 => interpretationOf library taxAdministrationExchangeCode taxAdministrationExchangePlan
      .taxAdministrationExchange .taxAdministrationExchange taxAdministrationExchange_every_paragraph (.ca19551x5 localTaxDataCase)
  | .ca19553 => interpretationOf library publicAssistanceDataCode publicAssistanceDataPlan
      .publicAssistanceData .publicAssistanceData publicAssistanceData_every_paragraph (.ca19553 aidInspectionExample)
  | .ca19555 => interpretationOf library publicAssistanceDataCode publicAssistanceDataPlan
      .publicAssistanceData .publicAssistanceData publicAssistanceData_every_paragraph (.ca19555 unearnedMatchCase)
  | .ca19557 => interpretationOf library publicAssistanceDataCode publicAssistanceDataPlan
      .publicAssistanceData .publicAssistanceData publicAssistanceData_every_paragraph (.ca19557 studentReturnExample)
  | .ca19554 => interpretationOf library controllerBusinessInformationCode controllerBusinessInformationPlan
      .controllerBusinessInformation .controllerBusinessInformation controllerBusinessInformation_every_paragraph (.ca19554 unclaimedExample)
  | .ca19554x1 => interpretationOf library reliefPaymentInformationCode reliefPaymentInformationPlan
      .reliefPaymentInformation .reliefPaymentInformation reliefPaymentInformation_every_paragraph (.ca19554x1 (paymentExchangeCase false))
  | .ca19554x2 => interpretationOf library reliefPaymentInformationCode reliefPaymentInformationPlan
      .reliefPaymentInformation .reliefPaymentInformation reliefPaymentInformation_every_paragraph (.ca19554x2 (paymentExchangeCase true))
  | .ca19560 => interpretationOf library publicAndPrivateReturnAccessCode publicAndPrivateReturnAccessPlan
      .publicAndPrivateReturnAccess .publicAndPrivateReturnAccess publicAndPrivateReturnAccess_every_paragraph (.ca19560 ⟨2025,2025,true,70000,true,true⟩)
  | .ca19561 => interpretationOf library publicAndPrivateReturnAccessCode publicAndPrivateReturnAccessPlan
      .publicAndPrivateReturnAccess .publicAndPrivateReturnAccess publicAndPrivateReturnAccess_every_paragraph (.ca19561 ⟨true,true,300,400,50,true⟩)
  | .ca19565 => interpretationOf library publicAndPrivateReturnAccessCode publicAndPrivateReturnAccessPlan
      .publicAndPrivateReturnAccess .publicAndPrivateReturnAccess publicAndPrivateReturnAccess_every_paragraph (.ca19565 exemptionPaperCase)
  | .ca19564 => interpretationOf library highIncomeStatisticsCode highIncomeStatisticsPlan
      .highIncomeStatistics .highIncomeStatistics highIncomeStatistics_every_paragraph (.ca19564 ⟨2025,[publicIncomeCase]⟩)
  | .ca19503 => interpretationOf library rulemakingAndReportsCode rulemakingAndReportsPlan
      .rulemakingAndReports .rulemakingAndReports rulemakingAndReports_every_paragraph (.ca19503 stateRegulationCase)
  | .ca19522 => interpretationOf library rulemakingAndReportsCode rulemakingAndReportsPlan
      .rulemakingAndReports .rulemakingAndReports rulemakingAndReports_every_paragraph (.ca19522 statutoryChangeExample)
  | .ca19504 => interpretationOf library subpoenasAndContactsCode subpoenasAndContactsPlan
      .subpoenasAndContacts .subpoenasAndContacts subpoenasAndContacts_every_paragraph (.ca19504 examinationDemandCase)
  | .ca19504x5 => interpretationOf library subpoenasAndContactsCode subpoenasAndContactsPlan
      .subpoenasAndContacts .subpoenasAndContacts subpoenasAndContacts_every_paragraph (.ca19504x5 softwareProceedingExample)
  | .ca19504x7 => interpretationOf library subpoenasAndContactsCode subpoenasAndContactsPlan
      .subpoenasAndContacts .subpoenasAndContacts subpoenasAndContacts_every_paragraph (.ca19504x7 thirdPartyRecordCase)
  | .ca19517 => interpretationOf library fiduciaryAndRetirementRecordsCode fiduciaryAndRetirementRecordsPlan
      .fiduciaryAndRetirementRecords .fiduciaryAndRetirementRecords fiduciaryAndRetirementRecords_every_paragraph (.ca19517 trustNoticeCase)
  | .ca19518 => interpretationOf library fiduciaryAndRetirementRecordsCode fiduciaryAndRetirementRecordsPlan
      .fiduciaryAndRetirementRecords .fiduciaryAndRetirementRecords fiduciaryAndRetirementRecords_every_paragraph (.ca19518 ⟨true,.partner 0 101 1000,false,true,true,true,false,true,false⟩)
  | .ca19523 => interpretationOf library professionalSanctionsCode professionalSanctionsPlan
      .professionalSanctions .professionalSanctions professionalSanctions_every_paragraph (.ca19523 ⟨true,true,true,true,true⟩)
  | .ca19523x5 => interpretationOf library professionalSanctionsCode professionalSanctionsPlan
      .professionalSanctions .professionalSanctions professionalSanctions_every_paragraph (.ca19523x5 disciplineOrderCase)
  | .ca19528 => interpretationOf library licenseAndPublicationCostsCode licenseAndPublicationCostsPlan
      .licenseAndPublicationCosts .licenseAndPublicationCosts licenseAndPublicationCosts_every_paragraph (.ca19528 licenseCureExample)
  | .ca19532 => interpretationOf library licenseAndPublicationCostsCode licenseAndPublicationCostsPlan
      .licenseAndPublicationCosts .licenseAndPublicationCosts licenseAndPublicationCosts_every_paragraph (.ca19532 ⟨.californiaPackageX,false,400,500,true⟩)
  | .ca19533 => interpretationOf library debtCollectionSequenceCode debtCollectionSequencePlan
      .debtCollectionSequence .debtCollectionSequence debtCollectionSequence_every_paragraph (.ca19533 priorityCollectionCase)
  | .ca19802 => interpretationOf library sameYearRefundActionCode sameYearRefundActionPlan
      .sameYearRefundAction .sameYearRefundAction sameYearRefundAction_every_paragraph (.ca19802 priorYearCase)
  | .ca19582 => interpretationOf library stateIncomeFormsCode stateIncomeFormsPlan
      .stateIncomeForms .stateIncomeForms stateIncomeForms_every_paragraph (.ca19582 ⟨⟨2025,1,1⟩,true,true,true,true⟩)
  | .ca19582x5 => interpretationOf library stateIncomeFormsCode stateIncomeFormsPlan
      .stateIncomeForms .stateIncomeForms stateIncomeForms_every_paragraph (.ca19582x5 shortFormRecord)
  | .ca19585 => interpretationOf library stateIncomeFormsCode stateIncomeFormsPlan
      .stateIncomeForms .stateIncomeForms stateIncomeForms_every_paragraph (.ca19585 residenceFilingCase)
  | .ca19586 => interpretationOf library calFileOutreachCode calFileOutreachPlan
      .calFileOutreach .calFileOutreach calFileOutreach_every_paragraph (.ca19586 paperlessCase)
  | .ca19590 => interpretationOf library specialTaxServiceChargesCode specialTaxServiceChargesPlan
      .specialTaxServiceCharges .specialTaxServiceCharges specialTaxServiceCharges_every_paragraph (.ca19590 serviceFeeCase)
  | .ca19591 => interpretationOf library specialTaxServiceChargesCode specialTaxServiceChargesPlan
      .specialTaxServiceCharges .specialTaxServiceCharges specialTaxServiceCharges_every_paragraph (.ca19591 serviceFeeCase)
  | .ca19602x5 => interpretationOf library behavioralHealthAnnualTransferCode behavioralHealthAnnualTransferPlan
      .behavioralHealthAnnualTransfer .behavioralHealthAnnualTransfer behavioralHealthAnnualTransfer_every_paragraph (.ca19602x5 behaviorExample)
  | .ca19604 => interpretationOf library refundAndCorporationFundsCode refundAndCorporationFundsPlan
      .refundAndCorporationFunds .refundAndCorporationFunds refundAndCorporationFunds_every_paragraph (.ca19604 ⟨230000,1600,500,true⟩)
  | .ca19611 => interpretationOf library refundAndCorporationFundsCode refundAndCorporationFundsPlan
      .refundAndCorporationFunds .refundAndCorporationFunds refundAndCorporationFunds_every_paragraph (.ca19611 ⟨11000,0,6000,true,1500,400⟩)
  | .ca19701 => interpretationOf library incomeCriminalGroundsCode incomeCriminalGroundsPlan
      .incomeCriminalGrounds .incomeCriminalGrounds incomeCriminalGrounds_every_paragraph (.ca19701 penalOmissionCase)
  | .ca19701x5 => interpretationOf library incomeCriminalGroundsCode incomeCriminalGroundsPlan
      .incomeCriminalGrounds .incomeCriminalGrounds incomeCriminalGrounds_every_paragraph (.ca19701x5 signingCase)
  | .ca19705 => interpretationOf library incomeCriminalGroundsCode incomeCriminalGroundsPlan
      .incomeCriminalGrounds .incomeCriminalGrounds incomeCriminalGrounds_every_paragraph (.ca19705 incomeFelonyCase)
  | .ca19169 => interpretationOf library collectorAndRefundOffensesCode collectorAndRefundOffensesPlan
      .collectorAndRefundOffenses .collectorAndRefundOffenses collectorAndRefundOffenses_every_paragraph (.ca19169 preparerRefundExample)
  | .ca19712 => interpretationOf library collectorAndRefundOffensesCode collectorAndRefundOffensesPlan
      .collectorAndRefundOffenses .collectorAndRefundOffenses collectorAndRefundOffenses_every_paragraph (.ca19712 preparerRefundExample)
  | .ca19713 => interpretationOf library collectorAndRefundOffensesCode collectorAndRefundOffensesPlan
      .collectorAndRefundOffenses .collectorAndRefundOffenses collectorAndRefundOffenses_every_paragraph (.ca19713 failedCollectorExample)
  | .ca19720 => interpretationOf library collectorAndRefundOffensesCode collectorAndRefundOffensesPlan
      .collectorAndRefundOffenses .collectorAndRefundOffenses collectorAndRefundOffenses_every_paragraph (.ca19720 refundWrongdoingCase)
  | .ca19721 => interpretationOf library collectorAndRefundOffensesCode collectorAndRefundOffensesPlan
      .collectorAndRefundOffenses .collectorAndRefundOffenses collectorAndRefundOffenses_every_paragraph (.ca19721 refundWrongdoingCase)
  | .ca19707 => interpretationOf library taxTrialsAndImmunitiesCode taxTrialsAndImmunitiesPlan
      .taxTrialsAndImmunities .taxTrialsAndImmunities taxTrialsAndImmunities_every_paragraph (.ca19707 defaultTrialPlace)
  | .ca19715 => interpretationOf library taxTrialsAndImmunitiesCode taxTrialsAndImmunitiesPlan
      .taxTrialsAndImmunities .taxTrialsAndImmunities taxTrialsAndImmunities_every_paragraph (.ca19715 abusivePromotionCase)
  | .ca19718 => interpretationOf library taxTrialsAndImmunitiesCode taxTrialsAndImmunitiesPlan
      .taxTrialsAndImmunities .taxTrialsAndImmunities taxTrialsAndImmunities_every_paragraph (.ca19718 immigrationWageCase)
  | .ca19719 => interpretationOf library taxTrialsAndImmunitiesCode taxTrialsAndImmunitiesPlan
      .taxTrialsAndImmunities .taxTrialsAndImmunities taxTrialsAndImmunities_every_paragraph (.ca19719 corporationDefenseCase)
  | .ca7072 => interpretationOf library applicationsForAmnestyCode applicationsForAmnestyPlan
      .applicationsForAmnesty .applicationsForAmnesty applicationsForAmnesty_every_paragraph (.ca7072 (amnestyIn2005 false))
  | .ca7073 => interpretationOf library applicationsForAmnestyCode applicationsForAmnestyPlan
      .applicationsForAmnesty .applicationsForAmnesty applicationsForAmnesty_every_paragraph (.ca7073 (amnestyIn2005 false))
  | .ca19732 => interpretationOf library applicationsForAmnestyCode applicationsForAmnestyPlan
      .applicationsForAmnesty .applicationsForAmnesty applicationsForAmnesty_every_paragraph (.ca19732 (amnestyIn2005 true))
  | .ca19733 => interpretationOf library applicationsForAmnestyCode applicationsForAmnestyPlan
      .applicationsForAmnesty .applicationsForAmnesty applicationsForAmnesty_every_paragraph (.ca19733 (amnestyIn2005 true))
  | .ca19735 => interpretationOf library applicationsForAmnestyCode applicationsForAmnestyPlan
      .applicationsForAmnesty .applicationsForAmnesty applicationsForAmnesty_every_paragraph (.ca19735 ⟨true,true,true⟩)
  | .ca19736 => interpretationOf library applicationsForAmnestyCode applicationsForAmnestyPlan
      .applicationsForAmnesty .applicationsForAmnesty applicationsForAmnesty_every_paragraph (.ca19736 ⟨true,true,true⟩)
  | .ca7074 => interpretationOf library amnestyInterestChargesCode amnestyInterestChargesPlan
      .amnestyInterestCharges .amnestyInterestCharges amnestyInterestCharges_every_paragraph (.ca7074 (priorProgramBalance false))
  | .ca19777x5 => interpretationOf library amnestyInterestChargesCode amnestyInterestChargesPlan
      .amnestyInterestCharges .amnestyInterestCharges amnestyInterestCharges_every_paragraph (.ca19777x5 (priorProgramBalance true))
  | .ca19751 => interpretationOf library voluntaryCorrectionCode voluntaryCorrectionPlan
      .voluntaryCorrection .voluntaryCorrection voluntaryCorrection_every_paragraph (.ca19751 (initiativeCase false))
  | .ca19761 => interpretationOf library voluntaryCorrectionCode voluntaryCorrectionPlan
      .voluntaryCorrection .voluntaryCorrection voluntaryCorrection_every_paragraph (.ca19761 (initiativeCase true))
  | .ca19753 => interpretationOf library voluntaryCorrectionCode voluntaryCorrectionPlan
      .voluntaryCorrection .voluntaryCorrection voluntaryCorrection_every_paragraph (.ca19753 (initiativeCase false))
  | .ca19763 => interpretationOf library voluntaryCorrectionCode voluntaryCorrectionPlan
      .voluntaryCorrection .voluntaryCorrection voluntaryCorrection_every_paragraph (.ca19763 (initiativeCase true))
  | .ca19754 => interpretationOf library voluntaryCorrectionCode voluntaryCorrectionPlan
      .voluntaryCorrection .voluntaryCorrection voluntaryCorrection_every_paragraph (.ca19754 (initiativeCase false))
  | .ca19764 => interpretationOf library voluntaryCorrectionCode voluntaryCorrectionPlan
      .voluntaryCorrection .voluntaryCorrection voluntaryCorrection_every_paragraph (.ca19764 (initiativeCase true))
  | .ca19762 => interpretationOf library voluntaryCorrectionCode voluntaryCorrectionPlan
      .voluntaryCorrection .voluntaryCorrection voluntaryCorrection_every_paragraph (.ca19762 (initiativeCase true))
  | .ca19752 => interpretationOf library voluntaryCorrectionCode voluntaryCorrectionPlan
      .voluntaryCorrection .voluntaryCorrection voluntaryCorrection_every_paragraph (.ca19752 vciPriorAppeal)
  | .ca19755 => interpretationOf library avoidancePeriodsAndChargesCode avoidancePeriodsAndChargesPlan
      .avoidancePeriodsAndCharges .avoidancePeriodsAndCharges avoidancePeriodsAndCharges_every_paragraph (.ca19755 avoidanceAssessmentCase)
  | .ca19777 => interpretationOf library avoidancePeriodsAndChargesCode avoidancePeriodsAndChargesPlan
      .avoidancePeriodsAndCharges .avoidancePeriodsAndCharges avoidancePeriodsAndCharges_every_paragraph (.ca19777 postContactCase)
  | .ca19161 => interpretationOf library challengesToStatePenaltiesCode challengesToStatePenaltiesPlan
      .challengesToStatePenalties .challengesToStatePenalties challengesToStatePenalties_every_paragraph (.ca19161 bankruptcyLateEstimate)
  | .ca19180 => interpretationOf library challengesToStatePenaltiesCode challengesToStatePenaltiesPlan
      .challengesToStatePenalties .challengesToStatePenalties challengesToStatePenalties_every_paragraph (.ca19180 disputedPromotion)
  | .ca19187 => interpretationOf library challengesToStatePenaltiesCode challengesToStatePenaltiesPlan
      .challengesToStatePenalties .challengesToStatePenalties challengesToStatePenalties_every_paragraph (.ca19187 stateApprovalCase)
  | .ca19166 => interpretationOf library statePreparerPenaltiesCode statePreparerPenaltiesPlan
      .statePreparerPenalties .statePreparerPenalties statePreparerPenalties_every_paragraph (.ca19166 challengedPreparer)
  | .ca19167 => interpretationOf library statePreparerPenaltiesCode statePreparerPenaltiesPlan
      .statePreparerPenalties .statePreparerPenalties statePreparerPenalties_every_paragraph (.ca19167 filingDefects)
  | .ca19168 => interpretationOf library statePreparerPenaltiesCode statePreparerPenaltiesPlan
      .statePreparerPenalties .statePreparerPenalties statePreparerPenalties_every_paragraph (.ca19168 19166)
  | .ca19170 => interpretationOf library statePreparerPenaltiesCode statePreparerPenaltiesPlan
      .statePreparerPenalties .statePreparerPenalties statePreparerPenalties_every_paragraph (.ca19170 twoPaperReturns)
  | .ca19171 => interpretationOf library statePreparerPenaltiesCode statePreparerPenaltiesPlan
      .statePreparerPenalties .statePreparerPenalties statePreparerPenalties_every_paragraph (.ca19171 groupPaperCase)
  | .ca19175 => interpretationOf library stateReportingPenaltiesCode stateReportingPenaltiesPlan
      .stateReportingPenalties .stateReportingPenalties stateReportingPenalties_every_paragraph (.ca19175 compensationCase)
  | .ca19176 => interpretationOf library stateReportingPenaltiesCode stateReportingPenaltiesPlan
      .stateReportingPenalties .stateReportingPenalties stateReportingPenalties_every_paragraph (.ca19176 waiverOfStatement)
  | .ca19183 => interpretationOf library stateReportingPenaltiesCode stateReportingPenaltiesPlan
      .stateReportingPenalties .stateReportingPenalties stateReportingPenalties_every_paragraph (.ca19183 (reportingTransition 2026))
  | .ca19184 => interpretationOf library stateReportingPenaltiesCode stateReportingPenaltiesPlan
      .stateReportingPenalties .stateReportingPenalties stateReportingPenalties_every_paragraph (.ca19184 savingsFailures)
  | .ca19185 => interpretationOf library valuationAndCharityPenaltiesCode valuationAndCharityPenaltiesPlan
      .valuationAndCharityPenalties .valuationAndCharityPenalties valuationAndCharityPenalties_every_paragraph (.ca19185 overvaluedProperty)
  | .ca19186 => interpretationOf library valuationAndCharityPenaltiesCode valuationAndCharityPenaltiesPlan
      .valuationAndCharityPenalties .valuationAndCharityPenalties valuationAndCharityPenalties_every_paragraph (.ca19186 unrelatedUseExample)
  | .ca19191 => interpretationOf library disclosureAuthorityAndDefaultsCode disclosureAuthorityAndDefaultsPlan
      .disclosureAuthorityAndDefaults .disclosureAuthorityAndDefaults disclosureAuthorityAndDefaults_every_paragraph (.ca19191 warehouseDisclosure)
  | .ca19192 => interpretationOf library disclosureAuthorityAndDefaultsCode disclosureAuthorityAndDefaultsPlan
      .disclosureAuthorityAndDefaults .disclosureAuthorityAndDefaults disclosureAuthorityAndDefaults_every_paragraph (.ca19192 warehouseMember)
  | .ca19194 => interpretationOf library disclosureAuthorityAndDefaultsCode disclosureAuthorityAndDefaultsPlan
      .disclosureAuthorityAndDefaults .disclosureAuthorityAndDefaults disclosureAuthorityAndDefaults_every_paragraph (.ca19194 defectiveVDA)
  | .ca19141x2 => interpretationOf library internationalInformationPenaltiesCode internationalInformationPenaltiesPlan
      .internationalInformationPenalties .internationalInformationPenalties internationalInformationPenalties_every_paragraph (.ca19141x2 controlChainCase)
  | .ca19141x5 => interpretationOf library internationalInformationPenaltiesCode internationalInformationPenaltiesPlan
      .internationalInformationPenalties .internationalInformationPenalties internationalInformationPenalties_every_paragraph (.ca19141x5 ownedDomesticReport)
  | .ca19141x6 => interpretationOf library unitaryBusinessRecordsCode unitaryBusinessRecordsPlan
      .unitaryBusinessRecords .unitaryBusinessRecords unitaryBusinessRecords_every_paragraph (.ca19141x6 affiliateRecords)

def catalog : List Code := [
  .ca19281, .ca19282, .ca19285, .ca19286, .ca19287,
  .ca19288, .ca19294, .ca19295x1, .ca19296, .ca19297,
  .ca19298, .ca19236, .ca19266, .ca19549, .ca19543,
  .ca19542x1, .ca19545, .ca19547, .ca19556, .ca19547x5,
  .ca19548, .ca19550, .ca19558, .ca19548x2, .ca19548x3,
  .ca19551x6, .ca19548x5, .ca19551x2, .ca19551x4, .ca19548x8,
  .ca19548x9, .ca19551, .ca19551x1, .ca19551x5, .ca19553,
  .ca19555, .ca19557, .ca19554, .ca19554x1, .ca19554x2,
  .ca19560, .ca19561, .ca19565, .ca19564, .ca19503,
  .ca19522, .ca19504, .ca19504x5, .ca19504x7, .ca19517,
  .ca19518, .ca19523, .ca19523x5, .ca19528, .ca19532,
  .ca19533, .ca19802, .ca19582, .ca19582x5, .ca19585,
  .ca19586, .ca19590, .ca19591, .ca19602x5, .ca19604,
  .ca19611, .ca19701, .ca19701x5, .ca19705, .ca19169,
  .ca19712, .ca19713, .ca19720, .ca19721, .ca19707,
  .ca19715, .ca19718, .ca19719, .ca7072, .ca7073,
  .ca19732, .ca19733, .ca19735, .ca19736, .ca7074,
  .ca19777x5, .ca19751, .ca19761, .ca19753, .ca19763,
  .ca19754, .ca19764, .ca19762, .ca19752, .ca19755,
  .ca19777, .ca19161, .ca19180, .ca19187, .ca19166,
  .ca19167, .ca19168, .ca19170, .ca19171, .ca19175,
  .ca19176, .ca19183, .ca19184, .ca19185, .ca19186,
  .ca19191, .ca19192, .ca19194, .ca19141x2, .ca19141x5,
  .ca19141x6]
end TaxLaw.StateProcedureCriminalCourtRulemakingLaw

import TaxLaw.HouseholdCreditsQuestions
namespace TaxLaw.HouseholdCreditsLaw
open ByText (Deduction fromRule)
open ReturnsAndCollectionLaw (resolve)
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)

def findRule (c : Code) : Question → Deduction Reply
  | .adviserSanction x => fromRule .adviserSanction (resolve (adviserSanctionRule c.label) x) _ (adviserSanction_cases c.label x)
  | .listDisclosure x => fromRule .listDisclosure (resolve (listDisclosureRule c.label) x) _ (listDisclosure_cases c.label x)
  | .disclosureDuty x => fromRule .disclosureDuty (resolve (disclosureDutyRule c.label) x) _ (disclosureDuty_cases c.label x)
  | .cleanVehicleTerms x => fromRule .cleanVehicleTerms (resolve (cleanVehicleTermsRule c.label) x) _ (cleanVehicleTerms_cases c.label x)
  | .procedureScope x => fromRule .procedureScope (resolve (procedureScopeRule c.label) x) _ (procedureScope_cases c.label x)
  | .cleanSystem x => fromRule .cleanSystem (resolve (cleanSystemRule c.label) x) _ (cleanSystem_cases c.label x)
  | .imputedRecovery x => fromRule .imputedRecovery (resolve (imputedRecoveryRule c.label) x) _ (imputedRecovery_cases c.label x)
  | .companyEV x => fromRule .companyEV (resolve (companyEVRule c.label) x) _ (companyEV_cases c.label x)
  | .deficiencyRebate x => fromRule .deficiencyRebate (resolve (deficiencyRebateRule c.label) x) _ (deficiencyRebate_cases c.label x)
  | .ftbCommunication x => fromRule .ftbCommunication (resolve (ftbCommunicationRule c.label) x) _ (ftbCommunication_cases c.label x)
  | .efficiencyItem x => fromRule .efficiencyItem (resolve (efficiencyItemRule c.label) x) _ (efficiencyItem_cases c.label x)
  | .corporateK1 x => fromRule .corporateK1 (resolve (corporateK1Rule c.label) x) _ (corporateK1_cases c.label x)
  | .changesOnStateAudit x => fromRule .changesOnStateAudit (resolve (changesOnStateAuditRule c.label) x) _ (changesOnStateAudit_cases c.label x)
  | .partnershipLitigation x => fromRule .partnershipLitigation (resolve (partnershipLitigationRule c.label) x) _ (partnershipLitigation_cases c.label x)
  | .penaltyCollection x => fromRule .penaltyCollection (resolve (penaltyCollectionRule c.label) x) _ (penaltyCollection_cases c.label x)
  | .charityDisclosure x => fromRule .charityDisclosure (resolve (charityDisclosureRule c.label) x) _ (charityDisclosure_cases c.label x)
  | .reviewYearAggregate x => fromRule .reviewYearAggregate (resolve (reviewYearAggregateRule c.label) x) _ (reviewYearAggregate_cases c.label x)
  | .incomeAccuracy x => fromRule .incomeAccuracy (resolve (incomeAccuracyRule c.label) x) _ (incomeAccuracy_cases c.label x)
  | .memberConsent x => fromRule .memberConsent (resolve (memberConsentRule c.label) x) _ (memberConsent_cases c.label x)
  | .whoPaysAdjustment x => fromRule .whoPaysAdjustment (resolve (whoPaysAdjustmentRule c.label) x) _ (whoPaysAdjustment_cases c.label x)
  | .scheduleCredit x => fromRule .scheduleCredit (resolve (scheduleCreditRule c.label) x) _ (scheduleCredit_cases c.label x)
  | .omittedTransaction x => fromRule .omittedTransaction (resolve (omittedTransactionRule c.label) x) _ (omittedTransaction_cases c.label x)
  | .ownerCountFine x => fromRule .ownerCountFine (resolve (ownerCountFineRule c.label) x) _ (ownerCountFine_cases c.label x)
  | .ownerStatementsDuty x => fromRule .ownerStatementsDuty (resolve (ownerStatementsDutyRule c.label) x) _ (ownerStatementsDuty_cases c.label x)
  | .auditElection x => fromRule .auditElection (resolve (auditElectionRule c.label) x) _ (auditElection_cases c.label x)
  | .disputedAmount x => fromRule .disputedAmount (resolve (disputedAmountRule c.label) x) _ (disputedAmount_cases c.label x)
  | .causeAndGoodFaith x => fromRule .causeAndGoodFaith (resolve (causeAndGoodFaithRule c.label) x) _ (causeAndGoodFaith_cases c.label x)
  | .portCredit x => fromRule .portCredit (resolve (portCreditRule c.label) x) _ (portCredit_cases c.label x)
  | .newStateLaw x => fromRule .newStateLaw (resolve (newStateLawRule c.label) x) _ (newStateLaw_cases c.label x)
  | .thirdPartyPayment x => fromRule .thirdPartyPayment (resolve (thirdPartyPaymentRule c.label) x) _ (thirdPartyPayment_cases c.label x)
  | .annualSaver x => fromRule .annualSaver (resolve (annualSaverRule c.label) x) _ (annualSaver_cases c.label x)
  | .incidentsAudit x => fromRule .incidentsAudit (resolve (incidentsAuditRule c.label) x) _ (incidentsAudit_cases c.label x)
  | .paymentSource x => fromRule .paymentSource (resolve (paymentSourceRule c.label) x) _ (paymentSource_cases c.label x)
  | .boatsAndCooperatives x => fromRule .boatsAndCooperatives (resolve (boatsAndCooperativesRule c.label) x) _ (boatsAndCooperatives_cases c.label x)
  | .payBoost x => fromRule .payBoost (resolve (payBoostRule c.label) x) _ (payBoost_cases c.label x)
  | .stateReports x => fromRule .stateReports (resolve (stateReportsRule c.label) x) _ (stateReports_cases c.label x)
  | .beneficiariesAndTrust x => fromRule .beneficiariesAndTrust (resolve (beneficiariesAndTrustRule c.label) x) _ (beneficiariesAndTrust_cases c.label x)
  | .lateAdviseeList x => fromRule .lateAdviseeList (resolve (lateAdviseeListRule c.label) x) _ (lateAdviseeList_cases c.label x)
  | .levyNotice x => fromRule .levyNotice (resolve (levyNoticeRule c.label) x) _ (levyNotice_cases c.label x)
  | .payTax x => fromRule .payTax (resolve (bothPayRule c.label) x) _ (payTax_exact c.label x)
  | .disabilityBill x => fromRule .disabilityBill (resolve (disabilityBill c.label) x) _ (disabilityReturns_exact c.label x)
  | .saverTax x => fromRule .saverTax (resolve (rothRule c.label) x) _ (roth_exact c.label x)
  | .solarTax x => fromRule .solarTax (resolve (energyBill c.label) x) _ (energy_tax_exact c.label x)
  | .autoTax x => fromRule .autoTax (resolve (atClosing c.label) x) _ (closing_credits_exact c.label x)
  | .auditTax x => fromRule .auditTax (resolve (twoLevelRule c.label) x) _ (sameIncomeTransfer_cases c.label x)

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
end TaxLaw.HouseholdCreditsLaw

import TaxLaw.AccessToDistrictCourt
import TaxLaw.BusinessCreditsRelatedTimeLimitsTexts
import TaxLaw.DamagesForTaxWrongs
import TaxLaw.DeclaratoryProtection
import TaxLaw.ForfeitureAndCertificates
import TaxLaw.JudicialRefundAndLevy
import TaxLaw.LitigationCostCeilings
import TaxLaw.OtherLimitationRules
import TaxLaw.RevenueAdministrationDuties
import TaxLaw.RevenueOffenseLimits
import TaxLaw.StampLicensesAndBonds
import TaxLaw.SuccessorsAndResolutions
import TaxLaw.TaxCourtFinalMandates
import TaxLaw.TaxCourtProceedings
import TaxLaw.TaxCourtSurvivorPay
import TaxLaw.TaxServicePrograms
import TaxLaw.TaxYearDeposits
import TaxLaw.VesselCapitalFunds
namespace TaxLaw.BusinessCreditsRelatedTimeLimitsLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | relatedTimeLimits (facts : RelatedTimeLimitsQuestion)
  | urgentProceedings (facts : UrgentProceedingsQuestion)
  | fiscalFormalities (facts : FiscalFormalitiesQuestion)
  | successorDisputes (facts : SuccessorDisputesQuestion)
  | federalOffenses (facts : FederalOffensesQuestion)
  | propertyForfeiture (facts : PropertyForfeitureQuestion)
  | districtRemedies (facts : DistrictRemediesQuestion)
  | treasuryDamages (facts : TreasuryDamagesQuestion)
  | recoverySuits (facts : RecoverySuitsQuestion)
  | statusPleadings (facts : StatusPleadingsQuestion)
  | legalCostCaps (facts : LegalCostCapsQuestion)
  | trialAndEvidence (facts : TrialAndEvidenceQuestion)
  | decisionAppeals (facts : DecisionAppealsQuestion)
  | judgeRetirement (facts : JudgeRetirementQuestion)
  | judgeSurvivors (facts : JudgeSurvivorsQuestion)
  | revenueProcessing (facts : RevenueProcessingQuestion)
  | marineTaxFund (facts : MarineTaxFundQuestion)
  | electedYearDeposits (facts : ElectedYearDepositsQuestion)
  | taxServiceGrants (facts : TaxServiceGrantsQuestion)
  | relatedTimeLimitsCalc (facts : RelatedTimeLimitsQuestion)
  | urgentProceedingsCalc (facts : EmergencyAssessment)
  | fiscalFormalitiesCalc (facts : FiscalFormalitiesQuestion)
  | successorDisputesCalc (facts : SuccessorDisputesQuestion)
  | federalOffensesCalc (facts : TaxOffense)
  | propertyForfeitureCalc (facts : PropertyForfeitureQuestion)
  | districtRemediesCalc (facts : DistrictRemediesQuestion)
  | treasuryDamagesCalc (facts : TreasuryDamagesQuestion)
  | recoverySuitsCalc (facts : RecoverySuitsQuestion)
  | statusPleadingsCalc (facts : DeclaratoryFacts)
  | legalCostCapsCalc (facts : FeeLitigation)
  | trialAndEvidenceCalc (facts : TrialAndEvidenceQuestion)
  | decisionAppealsCalc (facts : DecisionReview)
  | judgeRetirementCalc (facts : JudicialService)
  | judgeSurvivorsCalc (facts : SurvivorFacts)
  | revenueProcessingCalc (facts : RevenueProcessingQuestion)
  | marineTaxFundCalc (facts : ConstructionFund)
  | electedYearDepositsCalc (facts : AnnualEntity)
  | taxServiceGrantsCalc (facts : TaxServiceGrantsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | relatedTimeLimits (v : Judgments TradeEffect)
  | urgentProceedings (v : Judgments TradeEffect)
  | fiscalFormalities (v : Judgments TradeEffect)
  | successorDisputes (v : Judgments TradeEffect)
  | federalOffenses (v : Judgments TradeEffect)
  | propertyForfeiture (v : Judgments TradeEffect)
  | districtRemedies (v : Judgments TradeEffect)
  | treasuryDamages (v : Judgments TradeEffect)
  | recoverySuits (v : Judgments TradeEffect)
  | statusPleadings (v : Judgments TradeEffect)
  | legalCostCaps (v : Judgments TradeEffect)
  | trialAndEvidence (v : Judgments TradeEffect)
  | decisionAppeals (v : Judgments TradeEffect)
  | judgeRetirement (v : Judgments TradeEffect)
  | judgeSurvivors (v : Judgments TradeEffect)
  | revenueProcessing (v : Judgments TradeEffect)
  | marineTaxFund (v : Judgments TradeEffect)
  | electedYearDeposits (v : Judgments TradeEffect)
  | taxServiceGrants (v : Judgments TradeEffect)
  | relatedTimeLimitsCalc (v : OtherLimit)
  | urgentProceedingsCalc (v : EmergencyStatus)
  | fiscalFormalitiesCalc (v : StampOrBond)
  | successorDisputesCalc (v : DerivativeAndOffer)
  | federalOffensesCalc (v : Title26Sanction)
  | propertyForfeitureCalc (v : PropertySanction)
  | districtRemediesCalc (v : DistrictResponse)
  | treasuryDamagesCalc (v : CivilClaimResult)
  | recoverySuitsCalc (v : RecoveryResponse)
  | statusPleadingsCalc (v : DeclaratoryResult)
  | legalCostCapsCalc (v : CostCeilings)
  | trialAndEvidenceCalc (v : TrialResponse)
  | decisionAppealsCalc (v : ReviewMandate)
  | judgeRetirementCalc (v : JudicialPay)
  | judgeSurvivorsCalc (v : Annuity7448)
  | revenueProcessingCalc (v : AdministrativeDuty)
  | marineTaxFundCalc (v : FundBill)
  | electedYearDepositsCalc (v : EntityDepositOutcome)
  | taxServiceGrantsCalc (v : ServiceGrantResult)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .relatedTimeLimits x => ByText.fromRule .relatedTimeLimits
      (ReturnsAndCollectionLaw.resolve (relatedTimeLimitsRule c.label) x) _ (relatedTimeLimits_cases c.label x)
  | .urgentProceedings x => ByText.fromRule .urgentProceedings
      (ReturnsAndCollectionLaw.resolve (urgentProceedingsRule c.label) x) _ (urgentProceedings_cases c.label x)
  | .fiscalFormalities x => ByText.fromRule .fiscalFormalities
      (ReturnsAndCollectionLaw.resolve (fiscalFormalitiesRule c.label) x) _ (fiscalFormalities_cases c.label x)
  | .successorDisputes x => ByText.fromRule .successorDisputes
      (ReturnsAndCollectionLaw.resolve (successorDisputesRule c.label) x) _ (successorDisputes_cases c.label x)
  | .federalOffenses x => ByText.fromRule .federalOffenses
      (ReturnsAndCollectionLaw.resolve (federalOffensesRule c.label) x) _ (federalOffenses_cases c.label x)
  | .propertyForfeiture x => ByText.fromRule .propertyForfeiture
      (ReturnsAndCollectionLaw.resolve (propertyForfeitureRule c.label) x) _ (propertyForfeiture_cases c.label x)
  | .districtRemedies x => ByText.fromRule .districtRemedies
      (ReturnsAndCollectionLaw.resolve (districtRemediesRule c.label) x) _ (districtRemedies_cases c.label x)
  | .treasuryDamages x => ByText.fromRule .treasuryDamages
      (ReturnsAndCollectionLaw.resolve (treasuryDamagesRule c.label) x) _ (treasuryDamages_cases c.label x)
  | .recoverySuits x => ByText.fromRule .recoverySuits
      (ReturnsAndCollectionLaw.resolve (recoverySuitsRule c.label) x) _ (recoverySuits_cases c.label x)
  | .statusPleadings x => ByText.fromRule .statusPleadings
      (ReturnsAndCollectionLaw.resolve (statusPleadingsRule c.label) x) _ (statusPleadings_cases c.label x)
  | .legalCostCaps x => ByText.fromRule .legalCostCaps
      (ReturnsAndCollectionLaw.resolve (legalCostCapsRule c.label) x) _ (legalCostCaps_cases c.label x)
  | .trialAndEvidence x => ByText.fromRule .trialAndEvidence
      (ReturnsAndCollectionLaw.resolve (trialAndEvidenceRule c.label) x) _ (trialAndEvidence_cases c.label x)
  | .decisionAppeals x => ByText.fromRule .decisionAppeals
      (ReturnsAndCollectionLaw.resolve (decisionAppealsRule c.label) x) _ (decisionAppeals_cases c.label x)
  | .judgeRetirement x => ByText.fromRule .judgeRetirement
      (ReturnsAndCollectionLaw.resolve (judgeRetirementRule c.label) x) _ (judgeRetirement_cases c.label x)
  | .judgeSurvivors x => ByText.fromRule .judgeSurvivors
      (ReturnsAndCollectionLaw.resolve (judgeSurvivorsRule c.label) x) _ (judgeSurvivors_cases c.label x)
  | .revenueProcessing x => ByText.fromRule .revenueProcessing
      (ReturnsAndCollectionLaw.resolve (revenueProcessingRule c.label) x) _ (revenueProcessing_cases c.label x)
  | .marineTaxFund x => ByText.fromRule .marineTaxFund
      (ReturnsAndCollectionLaw.resolve (marineTaxFundRule c.label) x) _ (marineTaxFund_cases c.label x)
  | .electedYearDeposits x => ByText.fromRule .electedYearDeposits
      (ReturnsAndCollectionLaw.resolve (electedYearDepositsRule c.label) x) _ (electedYearDeposits_cases c.label x)
  | .taxServiceGrants x => ByText.fromRule .taxServiceGrants
      (ReturnsAndCollectionLaw.resolve (taxServiceGrantsRule c.label) x) _ (taxServiceGrants_cases c.label x)
  | .relatedTimeLimitsCalc x => ByText.fromRule .relatedTimeLimitsCalc
      (ReturnsAndCollectionLaw.resolve (relatedTimeLimitsCalcRule c.label) x) _ (relatedTimeLimitsCalc_exact c.label x)
  | .urgentProceedingsCalc x => ByText.fromRule .urgentProceedingsCalc
      (ReturnsAndCollectionLaw.resolve (urgentProceedingsCalcRule c.label) x) _ (urgentProceedingsCalc_exact c.label x)
  | .fiscalFormalitiesCalc x => ByText.fromRule .fiscalFormalitiesCalc
      (ReturnsAndCollectionLaw.resolve (fiscalFormalitiesCalcRule c.label) x) _ (fiscalFormalitiesCalc_exact c.label x)
  | .successorDisputesCalc x => ByText.fromRule .successorDisputesCalc
      (ReturnsAndCollectionLaw.resolve (successorDisputesCalcRule c.label) x) _ (successorDisputesCalc_exact c.label x)
  | .federalOffensesCalc x => ByText.fromRule .federalOffensesCalc
      (ReturnsAndCollectionLaw.resolve (federalOffensesCalcRule c.label) x) _ (federalOffensesCalc_exact c.label x)
  | .propertyForfeitureCalc x => ByText.fromRule .propertyForfeitureCalc
      (ReturnsAndCollectionLaw.resolve (propertyForfeitureCalcRule c.label) x) _ (propertyForfeitureCalc_exact c.label x)
  | .districtRemediesCalc x => ByText.fromRule .districtRemediesCalc
      (ReturnsAndCollectionLaw.resolve (districtRemediesCalcRule c.label) x) _ (districtRemediesCalc_exact c.label x)
  | .treasuryDamagesCalc x => ByText.fromRule .treasuryDamagesCalc
      (ReturnsAndCollectionLaw.resolve (treasuryDamagesCalcRule c.label) x) _ (treasuryDamagesCalc_exact c.label x)
  | .recoverySuitsCalc x => ByText.fromRule .recoverySuitsCalc
      (ReturnsAndCollectionLaw.resolve (recoverySuitsCalcRule c.label) x) _ (recoverySuitsCalc_exact c.label x)
  | .statusPleadingsCalc x => ByText.fromRule .statusPleadingsCalc
      (ReturnsAndCollectionLaw.resolve (statusPleadingsCalcRule c.label) x) _ (statusPleadingsCalc_exact c.label x)
  | .legalCostCapsCalc x => ByText.fromRule .legalCostCapsCalc
      (ReturnsAndCollectionLaw.resolve (legalCostCapsCalcRule c.label) x) _ (legalCostCapsCalc_exact c.label x)
  | .trialAndEvidenceCalc x => ByText.fromRule .trialAndEvidenceCalc
      (ReturnsAndCollectionLaw.resolve (trialAndEvidenceCalcRule c.label) x) _ (trialAndEvidenceCalc_exact c.label x)
  | .decisionAppealsCalc x => ByText.fromRule .decisionAppealsCalc
      (ReturnsAndCollectionLaw.resolve (decisionAppealsCalcRule c.label) x) _ (decisionAppealsCalc_exact c.label x)
  | .judgeRetirementCalc x => ByText.fromRule .judgeRetirementCalc
      (ReturnsAndCollectionLaw.resolve (judgeRetirementCalcRule c.label) x) _ (judgeRetirementCalc_exact c.label x)
  | .judgeSurvivorsCalc x => ByText.fromRule .judgeSurvivorsCalc
      (ReturnsAndCollectionLaw.resolve (judgeSurvivorsCalcRule c.label) x) _ (judgeSurvivorsCalc_exact c.label x)
  | .revenueProcessingCalc x => ByText.fromRule .revenueProcessingCalc
      (ReturnsAndCollectionLaw.resolve (revenueProcessingCalcRule c.label) x) _ (revenueProcessingCalc_exact c.label x)
  | .marineTaxFundCalc x => ByText.fromRule .marineTaxFundCalc
      (ReturnsAndCollectionLaw.resolve (marineTaxFundCalcRule c.label) x) _ (marineTaxFundCalc_exact c.label x)
  | .electedYearDepositsCalc x => ByText.fromRule .electedYearDepositsCalc
      (ReturnsAndCollectionLaw.resolve (electedYearDepositsCalcRule c.label) x) _ (electedYearDepositsCalc_exact c.label x)
  | .taxServiceGrantsCalc x => ByText.fromRule .taxServiceGrantsCalc
      (ReturnsAndCollectionLaw.resolve (taxServiceGrantsCalcRule c.label) x) _ (taxServiceGrantsCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsRelatedTimeLimitsLaw

import TaxLaw.AccrualAcrossTaxPeriods
import TaxLaw.AlcoholSanctionFindings
import TaxLaw.BusinessCreditsWineCharacteristicsTexts
import TaxLaw.Chapter53Assessments
import TaxLaw.ClaimableRefundWindows
import TaxLaw.DeclaredWineCharacteristics
import TaxLaw.ExemptAndPlanReturns
import TaxLaw.FederalLimitationClocks
import TaxLaw.FuelComplianceAssessments
import TaxLaw.LateReturnLedger
import TaxLaw.PayrollRecoveryProcess
import TaxLaw.PreassessmentDeposits
import TaxLaw.PreparerAssessments
import TaxLaw.ReportingYearPenalties
import TaxLaw.SpecificCivilAssessments
import TaxLaw.TobaccoClearance
import TaxLaw.TobaccoSiteFindings
import TaxLaw.ZoneReporting
namespace TaxLaw.BusinessCreditsWineCharacteristicsLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | wineCharacteristics (facts : WineCharacteristicsQuestion)
  | alcoholSanctions (facts : AlcoholSanctionsQuestion)
  | tobaccoArticles (facts : TobaccoArticlesQuestion)
  | tobaccoRegulation (facts : TobaccoRegulationQuestion)
  | chapter53Administration (facts : Chapter53AdministrationQuestion)
  | professionalAssessments (facts : ProfessionalAssessmentsQuestion)
  | civilCharges (facts : CivilChargesQuestion)
  | annualStatements (facts : AnnualStatementsQuestion)
  | fuelAssessment (facts : FuelAssessmentQuestion)
  | missingNotices (facts : MissingNoticesQuestion)
  | zoneReports (facts : ZoneReportsQuestion)
  | delinquentReturns (facts : DelinquentReturnsQuestion)
  | depositSanctions (facts : DepositSanctionsQuestion)
  | statutoryInterest (facts : StatutoryInterestQuestion)
  | depositInterest (facts : DepositInterestQuestion)
  | assessmentClocks (facts : AssessmentClocksQuestion)
  | refundLimitations (facts : RefundLimitationsQuestion)
  | wineCharacteristicsCalc (facts : WineReview)
  | alcoholSanctionsCalc (facts : LiquorCase)
  | tobaccoArticlesCalc (facts : TobaccoMovement)
  | tobaccoRegulationCalc (facts : TobaccoAudit)
  | chapter53AdministrationCalc (facts : Chapter53File)
  | professionalAssessmentsCalc (facts : PreparerFile)
  | civilChargesCalc (facts : CivilChargesQuestion)
  | annualStatementsCalc (facts : InformationYear)
  | fuelAssessmentCalc (facts : InspectionCharges)
  | missingNoticesCalc (facts : FailureOfNotice)
  | zoneReportsCalc (facts : ZoneReportingFacts)
  | delinquentReturnsCalc (facts : DelinquentFile)
  | depositSanctionsCalc (facts : DepositProceeding)
  | statutoryInterestCalc (facts : InterestItem)
  | depositInterestCalc (facts : TaxReserveFacts)
  | assessmentClocksCalc (facts : LimitationFacts)
  | refundLimitationsCalc (facts : RecoverableTax)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | wineCharacteristics (v : Judgments TradeEffect)
  | alcoholSanctions (v : Judgments TradeEffect)
  | tobaccoArticles (v : Judgments TradeEffect)
  | tobaccoRegulation (v : Judgments TradeEffect)
  | chapter53Administration (v : Judgments TradeEffect)
  | professionalAssessments (v : Judgments TradeEffect)
  | civilCharges (v : Judgments TradeEffect)
  | annualStatements (v : Judgments TradeEffect)
  | fuelAssessment (v : Judgments TradeEffect)
  | missingNotices (v : Judgments TradeEffect)
  | zoneReports (v : Judgments TradeEffect)
  | delinquentReturns (v : Judgments TradeEffect)
  | depositSanctions (v : Judgments TradeEffect)
  | statutoryInterest (v : Judgments TradeEffect)
  | depositInterest (v : Judgments TradeEffect)
  | assessmentClocks (v : Judgments TradeEffect)
  | refundLimitations (v : Judgments TradeEffect)
  | wineCharacteristicsCalc (v : WineAssessment)
  | alcoholSanctionsCalc (v : LiquorConsequence)
  | tobaccoArticlesCalc (v : TobaccoEntryBill)
  | tobaccoRegulationCalc (v : TobaccoDecision)
  | chapter53AdministrationCalc (v : Ch53Assessment)
  | professionalAssessmentsCalc (v : ProfessionalBill)
  | civilChargesCalc (v : CivilOutcome)
  | annualStatementsCalc (v : ReportingBill)
  | fuelAssessmentCalc (v : FuelCharges)
  | missingNoticesCalc (v : Charge6652)
  | zoneReportsCalc (v : ZoneReportCharge)
  | delinquentReturnsCalc (v : DelinquencyCharges)
  | depositSanctionsCalc (v : RecoveryDecision)
  | statutoryInterestCalc (v : TaxInterest)
  | depositInterestCalc (v : DepositBalances)
  | assessmentClocksCalc (v : EnforcementDates)
  | refundLimitationsCalc (v : RecoveryLimit)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .wineCharacteristics x => ByText.fromRule .wineCharacteristics
      (ReturnsAndCollectionLaw.resolve (wineCharacteristicsRule c.label) x) _ (wineCharacteristics_cases c.label x)
  | .alcoholSanctions x => ByText.fromRule .alcoholSanctions
      (ReturnsAndCollectionLaw.resolve (alcoholSanctionsRule c.label) x) _ (alcoholSanctions_cases c.label x)
  | .tobaccoArticles x => ByText.fromRule .tobaccoArticles
      (ReturnsAndCollectionLaw.resolve (tobaccoArticlesRule c.label) x) _ (tobaccoArticles_cases c.label x)
  | .tobaccoRegulation x => ByText.fromRule .tobaccoRegulation
      (ReturnsAndCollectionLaw.resolve (tobaccoRegulationRule c.label) x) _ (tobaccoRegulation_cases c.label x)
  | .chapter53Administration x => ByText.fromRule .chapter53Administration
      (ReturnsAndCollectionLaw.resolve (chapter53AdministrationRule c.label) x) _ (chapter53Administration_cases c.label x)
  | .professionalAssessments x => ByText.fromRule .professionalAssessments
      (ReturnsAndCollectionLaw.resolve (professionalAssessmentsRule c.label) x) _ (professionalAssessments_cases c.label x)
  | .civilCharges x => ByText.fromRule .civilCharges
      (ReturnsAndCollectionLaw.resolve (civilChargesRule c.label) x) _ (civilCharges_cases c.label x)
  | .annualStatements x => ByText.fromRule .annualStatements
      (ReturnsAndCollectionLaw.resolve (annualStatementsRule c.label) x) _ (annualStatements_cases c.label x)
  | .fuelAssessment x => ByText.fromRule .fuelAssessment
      (ReturnsAndCollectionLaw.resolve (fuelAssessmentRule c.label) x) _ (fuelAssessment_cases c.label x)
  | .missingNotices x => ByText.fromRule .missingNotices
      (ReturnsAndCollectionLaw.resolve (missingNoticesRule c.label) x) _ (missingNotices_cases c.label x)
  | .zoneReports x => ByText.fromRule .zoneReports
      (ReturnsAndCollectionLaw.resolve (zoneReportsRule c.label) x) _ (zoneReports_cases c.label x)
  | .delinquentReturns x => ByText.fromRule .delinquentReturns
      (ReturnsAndCollectionLaw.resolve (delinquentReturnsRule c.label) x) _ (delinquentReturns_cases c.label x)
  | .depositSanctions x => ByText.fromRule .depositSanctions
      (ReturnsAndCollectionLaw.resolve (depositSanctionsRule c.label) x) _ (depositSanctions_cases c.label x)
  | .statutoryInterest x => ByText.fromRule .statutoryInterest
      (ReturnsAndCollectionLaw.resolve (statutoryInterestRule c.label) x) _ (statutoryInterest_cases c.label x)
  | .depositInterest x => ByText.fromRule .depositInterest
      (ReturnsAndCollectionLaw.resolve (depositInterestRule c.label) x) _ (depositInterest_cases c.label x)
  | .assessmentClocks x => ByText.fromRule .assessmentClocks
      (ReturnsAndCollectionLaw.resolve (assessmentClocksRule c.label) x) _ (assessmentClocks_cases c.label x)
  | .refundLimitations x => ByText.fromRule .refundLimitations
      (ReturnsAndCollectionLaw.resolve (refundLimitationsRule c.label) x) _ (refundLimitations_cases c.label x)
  | .wineCharacteristicsCalc x => ByText.fromRule .wineCharacteristicsCalc
      (ReturnsAndCollectionLaw.resolve (wineCharacteristicsCalcRule c.label) x) _ (wineCharacteristicsCalc_exact c.label x)
  | .alcoholSanctionsCalc x => ByText.fromRule .alcoholSanctionsCalc
      (ReturnsAndCollectionLaw.resolve (alcoholSanctionsCalcRule c.label) x) _ (alcoholSanctionsCalc_exact c.label x)
  | .tobaccoArticlesCalc x => ByText.fromRule .tobaccoArticlesCalc
      (ReturnsAndCollectionLaw.resolve (tobaccoArticlesCalcRule c.label) x) _ (tobaccoArticlesCalc_exact c.label x)
  | .tobaccoRegulationCalc x => ByText.fromRule .tobaccoRegulationCalc
      (ReturnsAndCollectionLaw.resolve (tobaccoRegulationCalcRule c.label) x) _ (tobaccoRegulationCalc_exact c.label x)
  | .chapter53AdministrationCalc x => ByText.fromRule .chapter53AdministrationCalc
      (ReturnsAndCollectionLaw.resolve (chapter53AdministrationCalcRule c.label) x) _ (chapter53AdministrationCalc_exact c.label x)
  | .professionalAssessmentsCalc x => ByText.fromRule .professionalAssessmentsCalc
      (ReturnsAndCollectionLaw.resolve (professionalAssessmentsCalcRule c.label) x) _ (professionalAssessmentsCalc_exact c.label x)
  | .civilChargesCalc x => ByText.fromRule .civilChargesCalc
      (ReturnsAndCollectionLaw.resolve (civilChargesCalcRule c.label) x) _ (civilChargesCalc_exact c.label x)
  | .annualStatementsCalc x => ByText.fromRule .annualStatementsCalc
      (ReturnsAndCollectionLaw.resolve (annualStatementsCalcRule c.label) x) _ (annualStatementsCalc_exact c.label x)
  | .fuelAssessmentCalc x => ByText.fromRule .fuelAssessmentCalc
      (ReturnsAndCollectionLaw.resolve (fuelAssessmentCalcRule c.label) x) _ (fuelAssessmentCalc_exact c.label x)
  | .missingNoticesCalc x => ByText.fromRule .missingNoticesCalc
      (ReturnsAndCollectionLaw.resolve (missingNoticesCalcRule c.label) x) _ (missingNoticesCalc_exact c.label x)
  | .zoneReportsCalc x => ByText.fromRule .zoneReportsCalc
      (ReturnsAndCollectionLaw.resolve (zoneReportsCalcRule c.label) x) _ (zoneReportsCalc_exact c.label x)
  | .delinquentReturnsCalc x => ByText.fromRule .delinquentReturnsCalc
      (ReturnsAndCollectionLaw.resolve (delinquentReturnsCalcRule c.label) x) _ (delinquentReturnsCalc_exact c.label x)
  | .depositSanctionsCalc x => ByText.fromRule .depositSanctionsCalc
      (ReturnsAndCollectionLaw.resolve (depositSanctionsCalcRule c.label) x) _ (depositSanctionsCalc_exact c.label x)
  | .statutoryInterestCalc x => ByText.fromRule .statutoryInterestCalc
      (ReturnsAndCollectionLaw.resolve (statutoryInterestCalcRule c.label) x) _ (statutoryInterestCalc_exact c.label x)
  | .depositInterestCalc x => ByText.fromRule .depositInterestCalc
      (ReturnsAndCollectionLaw.resolve (depositInterestCalcRule c.label) x) _ (depositInterestCalc_exact c.label x)
  | .assessmentClocksCalc x => ByText.fromRule .assessmentClocksCalc
      (ReturnsAndCollectionLaw.resolve (assessmentClocksCalcRule c.label) x) _ (assessmentClocksCalc_exact c.label x)
  | .refundLimitationsCalc x => ByText.fromRule .refundLimitationsCalc
      (ReturnsAndCollectionLaw.resolve (refundLimitationsCalcRule c.label) x) _ (refundLimitationsCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsWineCharacteristicsLaw

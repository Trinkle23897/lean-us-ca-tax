import TaxLaw.AllocatedIncomeYears
import TaxLaw.BenefitsAtWorkAndHome
import TaxLaw.ClaimingEachAsset
import TaxLaw.CompensationByYear
import TaxLaw.CreditsByRank
import TaxLaw.CreditsOfSeparateHouseholds
import TaxLaw.DispositionByParties
import TaxLaw.FamilyReceiptPositions
import TaxLaw.IncidentYearClaims
import TaxLaw.IncomeDeductionsTransferEventsTexts
import TaxLaw.StateBenefitDecisions
import TaxLaw.SubstitutedPersonalCosts
namespace TaxLaw.IncomeDeductionsTransferEventsLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | transferEvents (facts : TransferEvents)
  | annualUnits (facts : AnnualHouseholds)
  | stateWorker (facts : StateBenefitQuestions)
  | creditTurn (facts : CreditYearQuery)
  | compensated (facts : CompensationFacts)
  | householdReceipts (facts : FamilyInclusion)
  | incidentRows (facts : NonwageClaims)
  | educationAndDwelling (facts : TrainingAndResidence)
  | individualExpenseBases (facts : StateDeductions)
  | incomeAcrossPeriods (facts : DeductibleInPeriod)
  | basisRecoveryYears (facts : DepreciationClaim)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | transferEvents (v : Judgments Effect)
  | annualUnits (v : Judgments Effect)
  | stateWorker (v : Judgments Effect)
  | creditTurn (v : Judgments Effect)
  | compensated (v : Judgments Effect)
  | householdReceipts (v : Judgments Effect)
  | incidentRows (v : Judgments Effect)
  | educationAndDwelling (v : Judgments Effect)
  | individualExpenseBases (v : Judgments Effect)
  | incomeAcrossPeriods (v : Judgments Effect)
  | basisRecoveryYears (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .transferEvents x => ByText.fromRule .transferEvents
      (ReturnsAndCollectionLaw.resolve (transferEventsRule c.label) x) _ (transferEvents_cases c.label x)
  | .annualUnits x => ByText.fromRule .annualUnits
      (ReturnsAndCollectionLaw.resolve (annualUnitsRule c.label) x) _ (annualUnits_cases c.label x)
  | .stateWorker x => ByText.fromRule .stateWorker
      (ReturnsAndCollectionLaw.resolve (stateWorkerRule c.label) x) _ (stateWorker_cases c.label x)
  | .creditTurn x => ByText.fromRule .creditTurn
      (ReturnsAndCollectionLaw.resolve (creditTurnRule c.label) x) _ (creditTurn_cases c.label x)
  | .compensated x => ByText.fromRule .compensated
      (ReturnsAndCollectionLaw.resolve (compensatedRule c.label) x) _ (compensated_cases c.label x)
  | .householdReceipts x => ByText.fromRule .householdReceipts
      (ReturnsAndCollectionLaw.resolve (householdReceiptsRule c.label) x) _ (householdReceipts_cases c.label x)
  | .incidentRows x => ByText.fromRule .incidentRows
      (ReturnsAndCollectionLaw.resolve (incidentRowsRule c.label) x) _ (incidentRows_cases c.label x)
  | .educationAndDwelling x => ByText.fromRule .educationAndDwelling
      (ReturnsAndCollectionLaw.resolve (educationAndDwellingRule c.label) x) _ (educationAndDwelling_cases c.label x)
  | .individualExpenseBases x => ByText.fromRule .individualExpenseBases
      (ReturnsAndCollectionLaw.resolve (individualExpenseBasesRule c.label) x) _ (individualExpenseBases_cases c.label x)
  | .incomeAcrossPeriods x => ByText.fromRule .incomeAcrossPeriods
      (ReturnsAndCollectionLaw.resolve (incomeAcrossPeriodsRule c.label) x) _ (incomeAcrossPeriods_cases c.label x)
  | .basisRecoveryYears x => ByText.fromRule .basisRecoveryYears
      (ReturnsAndCollectionLaw.resolve (basisRecoveryYearsRule c.label) x) _ (basisRecoveryYears_cases c.label x)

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
end TaxLaw.IncomeDeductionsTransferEventsLaw

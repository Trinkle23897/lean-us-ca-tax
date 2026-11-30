import TaxLaw.ExciseRemedySources
import TaxLaw.FranchiseAdditionalRights
import TaxLaw.FranchiseInterestAndPayments
import TaxLaw.FranchiseProcessSources
import TaxLaw.StateProcedureExciseErrorExpenseTexts
namespace TaxLaw.StateProcedureExciseErrorExpenseLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | exciseErrorExpense (facts : ExciseErrorExpenseQuestion)
  | exciseHearingExpense (facts : ExciseHearingExpenseQuestion)
  | exciseRecklessInjury (facts : ExciseRecklessInjuryQuestion)
  | exciseAdvocateRelease (facts : ExciseAdvocateReleaseQuestion)
  | exciseEmployeeDelay (facts : ExciseEmployeeDelayQuestion)
  | exciseWrittenReliance (facts : ExciseWrittenRelianceQuestion)
  | exciseLicenseWarning (facts : ExciseLicenseWarningQuestion)
  | franchiseProcess (facts : FranchiseProcessQuestion)
  | franchiseResidence (facts : FranchiseResidenceQuestion)
  | franchiseAdviceAndCosts (facts : FranchiseAdviceAndCostsQuestion)
  | franchiseLevyRemedies (facts : FranchiseLevyRemediesQuestion)
  | franchiseJudicialClaims (facts : FranchiseJudicialClaimsQuestion)
  | franchiseAdjustedRate (facts : FranchiseAdjustedRateQuestion)
  | franchiseRemittanceHistory (facts : FranchiseRemittanceHistoryQuestion)
  | exciseRemittanceRoute (facts : ExciseRemittanceRouteQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | exciseErrorExpense (v : Judgments Effect)
  | exciseHearingExpense (v : Judgments Effect)
  | exciseRecklessInjury (v : Judgments Effect)
  | exciseAdvocateRelease (v : Judgments Effect)
  | exciseEmployeeDelay (v : Judgments Effect)
  | exciseWrittenReliance (v : Judgments Effect)
  | exciseLicenseWarning (v : Judgments Effect)
  | franchiseProcess (v : Judgments Effect)
  | franchiseResidence (v : Judgments Effect)
  | franchiseAdviceAndCosts (v : Judgments Effect)
  | franchiseLevyRemedies (v : Judgments Effect)
  | franchiseJudicialClaims (v : Judgments Effect)
  | franchiseAdjustedRate (v : Judgments Effect)
  | franchiseRemittanceHistory (v : Judgments Effect)
  | exciseRemittanceRoute (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .exciseErrorExpense x => ByText.fromRule .exciseErrorExpense
      (ReturnsAndCollectionLaw.resolve (exciseErrorExpenseRule c.label) x) _ (exciseErrorExpense_cases c.label x)
  | .exciseHearingExpense x => ByText.fromRule .exciseHearingExpense
      (ReturnsAndCollectionLaw.resolve (exciseHearingExpenseRule c.label) x) _ (exciseHearingExpense_cases c.label x)
  | .exciseRecklessInjury x => ByText.fromRule .exciseRecklessInjury
      (ReturnsAndCollectionLaw.resolve (exciseRecklessInjuryRule c.label) x) _ (exciseRecklessInjury_cases c.label x)
  | .exciseAdvocateRelease x => ByText.fromRule .exciseAdvocateRelease
      (ReturnsAndCollectionLaw.resolve (exciseAdvocateReleaseRule c.label) x) _ (exciseAdvocateRelease_cases c.label x)
  | .exciseEmployeeDelay x => ByText.fromRule .exciseEmployeeDelay
      (ReturnsAndCollectionLaw.resolve (exciseEmployeeDelayRule c.label) x) _ (exciseEmployeeDelay_cases c.label x)
  | .exciseWrittenReliance x => ByText.fromRule .exciseWrittenReliance
      (ReturnsAndCollectionLaw.resolve (exciseWrittenRelianceRule c.label) x) _ (exciseWrittenReliance_cases c.label x)
  | .exciseLicenseWarning x => ByText.fromRule .exciseLicenseWarning
      (ReturnsAndCollectionLaw.resolve (exciseLicenseWarningRule c.label) x) _ (exciseLicenseWarning_cases c.label x)
  | .franchiseProcess x => ByText.fromRule .franchiseProcess
      (ReturnsAndCollectionLaw.resolve (franchiseProcessRule c.label) x) _ (franchiseProcess_cases c.label x)
  | .franchiseResidence x => ByText.fromRule .franchiseResidence
      (ReturnsAndCollectionLaw.resolve (franchiseResidenceRule c.label) x) _ (franchiseResidence_cases c.label x)
  | .franchiseAdviceAndCosts x => ByText.fromRule .franchiseAdviceAndCosts
      (ReturnsAndCollectionLaw.resolve (franchiseAdviceAndCostsRule c.label) x) _ (franchiseAdviceAndCosts_cases c.label x)
  | .franchiseLevyRemedies x => ByText.fromRule .franchiseLevyRemedies
      (ReturnsAndCollectionLaw.resolve (franchiseLevyRemediesRule c.label) x) _ (franchiseLevyRemedies_cases c.label x)
  | .franchiseJudicialClaims x => ByText.fromRule .franchiseJudicialClaims
      (ReturnsAndCollectionLaw.resolve (franchiseJudicialClaimsRule c.label) x) _ (franchiseJudicialClaims_cases c.label x)
  | .franchiseAdjustedRate x => ByText.fromRule .franchiseAdjustedRate
      (ReturnsAndCollectionLaw.resolve (franchiseAdjustedRateRule c.label) x) _ (franchiseAdjustedRate_cases c.label x)
  | .franchiseRemittanceHistory x => ByText.fromRule .franchiseRemittanceHistory
      (ReturnsAndCollectionLaw.resolve (franchiseRemittanceHistoryRule c.label) x) _ (franchiseRemittanceHistory_cases c.label x)
  | .exciseRemittanceRoute x => ByText.fromRule .exciseRemittanceRoute
      (ReturnsAndCollectionLaw.resolve (exciseRemittanceRouteRule c.label) x) _ (exciseRemittanceRoute_cases c.label x)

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
end TaxLaw.StateProcedureExciseErrorExpenseLaw

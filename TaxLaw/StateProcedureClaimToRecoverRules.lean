import TaxLaw.ExciseRefundLitigation
import TaxLaw.StateCorporateAssessmentExtras
import TaxLaw.StateProcedureClaimToRecoverTexts
import TaxLaw.StateWaiverAndRecoveryFees
namespace TaxLaw.StateProcedureClaimToRecoverLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | claimToRecover (facts : ClaimToRecoverQuestion)
  | exciseNoticeActions (facts : ExciseNoticeActionsQuestion)
  | refundAwards (facts : RefundAwardsQuestion)
  | processAndParties (facts : ProcessAndPartiesQuestion)
  | waiverAndRecoveryFees (facts : WaiverAndRecoveryFeesQuestion)
  | corporateAssessmentExtras (facts : CorporateAssessmentExtrasQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | claimToRecover (v : Judgments RefundActionResult)
  | exciseNoticeActions (v : Judgments RefundActionResult)
  | refundAwards (v : Judgments RefundActionResult)
  | processAndParties (v : Judgments RefundActionResult)
  | waiverAndRecoveryFees (v : Judgments Effect)
  | corporateAssessmentExtras (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .claimToRecover x => ByText.fromRule .claimToRecover
      (ReturnsAndCollectionLaw.resolve (claimToRecoverRule c.label) x) _ (claimToRecover_cases c.label x)
  | .exciseNoticeActions x => ByText.fromRule .exciseNoticeActions
      (ReturnsAndCollectionLaw.resolve (exciseNoticeActionsRule c.label) x) _ (exciseNoticeActions_cases c.label x)
  | .refundAwards x => ByText.fromRule .refundAwards
      (ReturnsAndCollectionLaw.resolve (refundAwardsRule c.label) x) _ (refundAwards_cases c.label x)
  | .processAndParties x => ByText.fromRule .processAndParties
      (ReturnsAndCollectionLaw.resolve (processAndPartiesRule c.label) x) _ (processAndParties_cases c.label x)
  | .waiverAndRecoveryFees x => ByText.fromRule .waiverAndRecoveryFees
      (ReturnsAndCollectionLaw.resolve (waiverAndRecoveryFeesRule c.label) x) _ (waiverAndRecoveryFees_cases c.label x)
  | .corporateAssessmentExtras x => ByText.fromRule .corporateAssessmentExtras
      (ReturnsAndCollectionLaw.resolve (corporateAssessmentExtrasRule c.label) x) _ (corporateAssessmentExtras_cases c.label x)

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
end TaxLaw.StateProcedureClaimToRecoverLaw

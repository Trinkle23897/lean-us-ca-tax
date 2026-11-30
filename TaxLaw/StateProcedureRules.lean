import TaxLaw.ExciseAuditSources
import TaxLaw.ExciseRefundSources
import TaxLaw.StateProcedureTexts
namespace TaxLaw.StateProcedureLaw
open Lean
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | exciseForcedClaim (facts : ExciseForcedClaimQuestion)
  | exciseDelay (facts : ExciseDelayQuestion)
  | exciseTolling (facts : ExciseTollingQuestion)
  | decedentNotice (facts : DecedentNoticeQuestion)
  | exciseRecovery (facts : ExciseRecoveryQuestion)
  | trialLocation (facts : TrialLocationQuestion)
  | stateProsecution (facts : StateProsecutionQuestion)
  | refundGrace (facts : RefundGraceQuestion)
  | exciseAuditChoice (facts : ExciseAuditChoiceQuestion)
  | exciseAuditEligibility (facts : ExciseAuditEligibilityQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | exciseForcedClaim (v : Judgments Effect)
  | exciseDelay (v : Judgments Effect)
  | exciseTolling (v : Judgments Effect)
  | decedentNotice (v : Judgments Effect)
  | exciseRecovery (v : Judgments Effect)
  | trialLocation (v : Judgments Effect)
  | stateProsecution (v : Judgments Effect)
  | refundGrace (v : Judgments Effect)
  | exciseAuditChoice (v : Judgments Effect)
  | exciseAuditEligibility (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .exciseForcedClaim x => ByText.fromRule .exciseForcedClaim
      (ReturnsAndCollectionLaw.resolve (exciseForcedClaimRule c.label) x) _ (exciseForcedClaim_cases c.label x)
  | .exciseDelay x => ByText.fromRule .exciseDelay
      (ReturnsAndCollectionLaw.resolve (exciseDelayRule c.label) x) _ (exciseDelay_cases c.label x)
  | .exciseTolling x => ByText.fromRule .exciseTolling
      (ReturnsAndCollectionLaw.resolve (exciseTollingRule c.label) x) _ (exciseTolling_cases c.label x)
  | .decedentNotice x => ByText.fromRule .decedentNotice
      (ReturnsAndCollectionLaw.resolve (decedentNoticeRule c.label) x) _ (decedentNotice_cases c.label x)
  | .exciseRecovery x => ByText.fromRule .exciseRecovery
      (ReturnsAndCollectionLaw.resolve (exciseRecoveryRule c.label) x) _ (exciseRecovery_cases c.label x)
  | .trialLocation x => ByText.fromRule .trialLocation
      (ReturnsAndCollectionLaw.resolve (trialLocationRule c.label) x) _ (trialLocation_cases c.label x)
  | .stateProsecution x => ByText.fromRule .stateProsecution
      (ReturnsAndCollectionLaw.resolve (stateProsecutionRule c.label) x) _ (stateProsecution_cases c.label x)
  | .refundGrace x => ByText.fromRule .refundGrace
      (ReturnsAndCollectionLaw.resolve (refundGraceRule c.label) x) _ (refundGrace_cases c.label x)
  | .exciseAuditChoice x => ByText.fromRule .exciseAuditChoice
      (ReturnsAndCollectionLaw.resolve (exciseAuditChoiceRule c.label) x) _ (exciseAuditChoice_cases c.label x)
  | .exciseAuditEligibility x => ByText.fromRule .exciseAuditEligibility
      (ReturnsAndCollectionLaw.resolve (exciseAuditEligibilityRule c.label) x) _ (exciseAuditEligibility_cases c.label x)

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
end TaxLaw.StateProcedureLaw

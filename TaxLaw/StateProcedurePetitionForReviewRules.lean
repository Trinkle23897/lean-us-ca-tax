import TaxLaw.LatePaymentsAndReturns
import TaxLaw.ReviewOfExciseAssessments
import TaxLaw.StateProcedurePetitionForReviewTexts
namespace TaxLaw.StateProcedurePetitionForReviewLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | petitionForReview (facts : PetitionForReviewQuestion)
  | reconsiderWithHearing (facts : ReconsiderWithHearingQuestion)
  | modifyDetermination (facts : ModifyDeterminationQuestion)
  | balanceWhenFinal (facts : BalanceWhenFinalQuestion)
  | fuelLedgerNotice (facts : FuelLedgerNoticeQuestion)
  | periodDelinquency (facts : PeriodDelinquencyQuestion)
  | wasteInstallments (facts : WasteInstallmentsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | petitionForReview (v : Judgments Effect)
  | reconsiderWithHearing (v : Judgments Effect)
  | modifyDetermination (v : Judgments Effect)
  | balanceWhenFinal (v : Judgments Effect)
  | fuelLedgerNotice (v : Judgments Effect)
  | periodDelinquency (v : Judgments Effect)
  | wasteInstallments (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .petitionForReview x => ByText.fromRule .petitionForReview
      (ReturnsAndCollectionLaw.resolve (petitionForReviewRule c.label) x) _ (petitionForReview_cases c.label x)
  | .reconsiderWithHearing x => ByText.fromRule .reconsiderWithHearing
      (ReturnsAndCollectionLaw.resolve (reconsiderWithHearingRule c.label) x) _ (reconsiderWithHearing_cases c.label x)
  | .modifyDetermination x => ByText.fromRule .modifyDetermination
      (ReturnsAndCollectionLaw.resolve (modifyDeterminationRule c.label) x) _ (modifyDetermination_cases c.label x)
  | .balanceWhenFinal x => ByText.fromRule .balanceWhenFinal
      (ReturnsAndCollectionLaw.resolve (balanceWhenFinalRule c.label) x) _ (balanceWhenFinal_cases c.label x)
  | .fuelLedgerNotice x => ByText.fromRule .fuelLedgerNotice
      (ReturnsAndCollectionLaw.resolve (fuelLedgerNoticeRule c.label) x) _ (fuelLedgerNotice_cases c.label x)
  | .periodDelinquency x => ByText.fromRule .periodDelinquency
      (ReturnsAndCollectionLaw.resolve (periodDelinquencyRule c.label) x) _ (periodDelinquency_cases c.label x)
  | .wasteInstallments x => ByText.fromRule .wasteInstallments
      (ReturnsAndCollectionLaw.resolve (wasteInstallmentsRule c.label) x) _ (wasteInstallments_cases c.label x)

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
end TaxLaw.StateProcedurePetitionForReviewLaw

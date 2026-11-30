import TaxLaw.CreditsAgainstExciseDebt
import TaxLaw.ExciseRefundClocks
import TaxLaw.LiensAndTaxJudgments
import TaxLaw.StateProcedureInsolvencyPreferenceTexts
namespace TaxLaw.StateProcedureInsolvencyPreferenceLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | insolvencyPreference (facts : InsolvencyPreferenceQuestion)
  | cancelUnlawfulTax (facts : CancelUnlawfulTaxQuestion)
  | creditExcessLedger (facts : CreditExcessLedgerQuestion)
  | returnOfExcessCharge (facts : ReturnOfExcessChargeQuestion)
  | incomeRefundDocument (facts : IncomeRefundDocumentQuestion)
  | incompleteFranchiseTax (facts : IncompleteFranchiseTaxQuestion)
  | agencyRefundClock (facts : AgencyRefundClockQuestion)
  | deemedTimelyLaterPayments (facts : DeemedTimelyLaterPaymentsQuestion)
  | creationOfLiens (facts : CreationOfLiensQuestion)
  | dishonoredTaxDraft (facts : DishonoredTaxDraftQuestion)
  | alternateLienSecurity (facts : AlternateLienSecurityQuestion)
  | mistakenLienProcedure (facts : MistakenLienProcedureQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | insolvencyPreference (v : Judgments Effect)
  | cancelUnlawfulTax (v : Judgments Effect)
  | creditExcessLedger (v : Judgments Effect)
  | returnOfExcessCharge (v : Judgments Effect)
  | incomeRefundDocument (v : Judgments Effect)
  | incompleteFranchiseTax (v : Judgments Effect)
  | agencyRefundClock (v : Judgments Effect)
  | deemedTimelyLaterPayments (v : Judgments Effect)
  | creationOfLiens (v : Judgments Effect)
  | dishonoredTaxDraft (v : Judgments Effect)
  | alternateLienSecurity (v : Judgments Effect)
  | mistakenLienProcedure (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .insolvencyPreference x => ByText.fromRule .insolvencyPreference
      (ReturnsAndCollectionLaw.resolve (insolvencyPreferenceRule c.label) x) _ (insolvencyPreference_cases c.label x)
  | .cancelUnlawfulTax x => ByText.fromRule .cancelUnlawfulTax
      (ReturnsAndCollectionLaw.resolve (cancelUnlawfulTaxRule c.label) x) _ (cancelUnlawfulTax_cases c.label x)
  | .creditExcessLedger x => ByText.fromRule .creditExcessLedger
      (ReturnsAndCollectionLaw.resolve (creditExcessLedgerRule c.label) x) _ (creditExcessLedger_cases c.label x)
  | .returnOfExcessCharge x => ByText.fromRule .returnOfExcessCharge
      (ReturnsAndCollectionLaw.resolve (returnOfExcessChargeRule c.label) x) _ (returnOfExcessCharge_cases c.label x)
  | .incomeRefundDocument x => ByText.fromRule .incomeRefundDocument
      (ReturnsAndCollectionLaw.resolve (incomeRefundDocumentRule c.label) x) _ (incomeRefundDocument_cases c.label x)
  | .incompleteFranchiseTax x => ByText.fromRule .incompleteFranchiseTax
      (ReturnsAndCollectionLaw.resolve (incompleteFranchiseTaxRule c.label) x) _ (incompleteFranchiseTax_cases c.label x)
  | .agencyRefundClock x => ByText.fromRule .agencyRefundClock
      (ReturnsAndCollectionLaw.resolve (agencyRefundClockRule c.label) x) _ (agencyRefundClock_cases c.label x)
  | .deemedTimelyLaterPayments x => ByText.fromRule .deemedTimelyLaterPayments
      (ReturnsAndCollectionLaw.resolve (deemedTimelyLaterPaymentsRule c.label) x) _ (deemedTimelyLaterPayments_cases c.label x)
  | .creationOfLiens x => ByText.fromRule .creationOfLiens
      (ReturnsAndCollectionLaw.resolve (creationOfLiensRule c.label) x) _ (creationOfLiens_cases c.label x)
  | .dishonoredTaxDraft x => ByText.fromRule .dishonoredTaxDraft
      (ReturnsAndCollectionLaw.resolve (dishonoredTaxDraftRule c.label) x) _ (dishonoredTaxDraft_cases c.label x)
  | .alternateLienSecurity x => ByText.fromRule .alternateLienSecurity
      (ReturnsAndCollectionLaw.resolve (alternateLienSecurityRule c.label) x) _ (alternateLienSecurity_cases c.label x)
  | .mistakenLienProcedure x => ByText.fromRule .mistakenLienProcedure
      (ReturnsAndCollectionLaw.resolve (mistakenLienProcedureRule c.label) x) _ (mistakenLienProcedure_cases c.label x)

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
end TaxLaw.StateProcedureInsolvencyPreferenceLaw

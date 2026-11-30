import TaxLaw.ExciseAuditSources
import TaxLaw.StateProcedureExciseAuditDutiesTexts
import TaxLaw.TaxpayerRightsSources
namespace TaxLaw.StateProcedureExciseAuditDutiesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | exciseAuditDuties (facts : ExciseAuditDutiesQuestion)
  | exciseInspection (facts : ExciseInspectionQuestion)
  | exciseAuditBill (facts : ExciseAuditBillQuestion)
  | safeguardScope (facts : SafeguardScopeQuestion)
  | safeguardStay (facts : SafeguardStayQuestion)
  | payerHearing (facts : PayerHearingQuestion)
  | staffRevenueGoals (facts : StaffRevenueGoalsQuestion)
  | staffContact (facts : StaffContactQuestion)
  | overdueReviews (facts : OverdueReviewsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | exciseAuditDuties (v : Judgments Effect)
  | exciseInspection (v : Judgments Effect)
  | exciseAuditBill (v : Judgments Effect)
  | safeguardScope (v : Judgments Effect)
  | safeguardStay (v : Judgments Effect)
  | payerHearing (v : Judgments Effect)
  | staffRevenueGoals (v : Judgments Effect)
  | staffContact (v : Judgments Effect)
  | overdueReviews (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .exciseAuditDuties x => ByText.fromRule .exciseAuditDuties
      (ReturnsAndCollectionLaw.resolve (exciseAuditDutiesRule c.label) x) _ (exciseAuditDuties_cases c.label x)
  | .exciseInspection x => ByText.fromRule .exciseInspection
      (ReturnsAndCollectionLaw.resolve (exciseInspectionRule c.label) x) _ (exciseInspection_cases c.label x)
  | .exciseAuditBill x => ByText.fromRule .exciseAuditBill
      (ReturnsAndCollectionLaw.resolve (exciseAuditBillRule c.label) x) _ (exciseAuditBill_cases c.label x)
  | .safeguardScope x => ByText.fromRule .safeguardScope
      (ReturnsAndCollectionLaw.resolve (safeguardScopeRule c.label) x) _ (safeguardScope_cases c.label x)
  | .safeguardStay x => ByText.fromRule .safeguardStay
      (ReturnsAndCollectionLaw.resolve (safeguardStayRule c.label) x) _ (safeguardStay_cases c.label x)
  | .payerHearing x => ByText.fromRule .payerHearing
      (ReturnsAndCollectionLaw.resolve (payerHearingRule c.label) x) _ (payerHearing_cases c.label x)
  | .staffRevenueGoals x => ByText.fromRule .staffRevenueGoals
      (ReturnsAndCollectionLaw.resolve (staffRevenueGoalsRule c.label) x) _ (staffRevenueGoals_cases c.label x)
  | .staffContact x => ByText.fromRule .staffContact
      (ReturnsAndCollectionLaw.resolve (staffContactRule c.label) x) _ (staffContact_cases c.label x)
  | .overdueReviews x => ByText.fromRule .overdueReviews
      (ReturnsAndCollectionLaw.resolve (overdueReviewsRule c.label) x) _ (overdueReviews_cases c.label x)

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
end TaxLaw.StateProcedureExciseAuditDutiesLaw

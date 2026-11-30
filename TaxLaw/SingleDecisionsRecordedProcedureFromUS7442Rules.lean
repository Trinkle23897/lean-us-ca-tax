import TaxLaw.RecordedEstate
import TaxLaw.RecordedIncome
import TaxLaw.RecordedIncomeFrom24905_5
import TaxLaw.RecordedInsurance
import TaxLaw.RecordedProcedureFromUS7442
import TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Texts
namespace TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | recordedProcedureFromUS7442 (facts : RecordedProcedureFromUS7442Question)
  | recordedInsurance (facts : RecordedInsuranceQuestion)
  | recordedEstate (facts : RecordedEstateQuestion)
  | recordedIncome (facts : RecordedIncomeQuestion)
  | recordedIncomeFrom24905_5 (facts : RecordedIncomeFrom24905_5Question)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | recordedProcedureFromUS7442 (v : Judgments Finding)
  | recordedInsurance (v : Judgments Finding)
  | recordedEstate (v : Judgments Finding)
  | recordedIncome (v : Judgments Finding)
  | recordedIncomeFrom24905_5 (v : Judgments Finding)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .recordedProcedureFromUS7442 x => ByText.fromRule .recordedProcedureFromUS7442
      (ReturnsAndCollectionLaw.resolve (recordedProcedureFromUS7442Rule c.label) x) _ (recordedProcedureFromUS7442_cases c.label x)
  | .recordedInsurance x => ByText.fromRule .recordedInsurance
      (ReturnsAndCollectionLaw.resolve (recordedInsuranceRule c.label) x) _ (recordedInsurance_cases c.label x)
  | .recordedEstate x => ByText.fromRule .recordedEstate
      (ReturnsAndCollectionLaw.resolve (recordedEstateRule c.label) x) _ (recordedEstate_cases c.label x)
  | .recordedIncome x => ByText.fromRule .recordedIncome
      (ReturnsAndCollectionLaw.resolve (recordedIncomeRule c.label) x) _ (recordedIncome_cases c.label x)
  | .recordedIncomeFrom24905_5 x => ByText.fromRule .recordedIncomeFrom24905_5
      (ReturnsAndCollectionLaw.resolve (recordedIncomeFrom24905_5Rule c.label) x) _ (recordedIncomeFrom24905_5_cases c.label x)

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
end TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Law

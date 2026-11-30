import TaxLaw.RevenueCollectionActions
import TaxLaw.StateProcedureCalamityReliefTexts
import TaxLaw.TaxEmergencyReliefSources
namespace TaxLaw.StateProcedureCalamityReliefLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | calamityRelief (facts : CalamityReliefQuestion)
  | salesPenaltyRelief (facts : SalesPenaltyReliefQuestion)
  | modifiedRateInterest (facts : ModifiedRateInterestQuestion)
  | dailyInterestAdjustment (facts : DailyInterestAdjustmentQuestion)
  | exciseDisasterExtension (facts : ExciseDisasterExtensionQuestion)
  | salesBudgetExtension (facts : SalesBudgetExtensionQuestion)
  | publicTaxWarrant (facts : PublicTaxWarrantQuestion)
  | taxWarrantExpense (facts : TaxWarrantExpenseQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | calamityRelief (v : Judgments Effect)
  | salesPenaltyRelief (v : Judgments Effect)
  | modifiedRateInterest (v : Judgments Effect)
  | dailyInterestAdjustment (v : Judgments Effect)
  | exciseDisasterExtension (v : Judgments Effect)
  | salesBudgetExtension (v : Judgments Effect)
  | publicTaxWarrant (v : Judgments Effect)
  | taxWarrantExpense (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .calamityRelief x => ByText.fromRule .calamityRelief
      (ReturnsAndCollectionLaw.resolve (calamityReliefRule c.label) x) _ (calamityRelief_cases c.label x)
  | .salesPenaltyRelief x => ByText.fromRule .salesPenaltyRelief
      (ReturnsAndCollectionLaw.resolve (salesPenaltyReliefRule c.label) x) _ (salesPenaltyRelief_cases c.label x)
  | .modifiedRateInterest x => ByText.fromRule .modifiedRateInterest
      (ReturnsAndCollectionLaw.resolve (modifiedRateInterestRule c.label) x) _ (modifiedRateInterest_cases c.label x)
  | .dailyInterestAdjustment x => ByText.fromRule .dailyInterestAdjustment
      (ReturnsAndCollectionLaw.resolve (dailyInterestAdjustmentRule c.label) x) _ (dailyInterestAdjustment_cases c.label x)
  | .exciseDisasterExtension x => ByText.fromRule .exciseDisasterExtension
      (ReturnsAndCollectionLaw.resolve (exciseDisasterExtensionRule c.label) x) _ (exciseDisasterExtension_cases c.label x)
  | .salesBudgetExtension x => ByText.fromRule .salesBudgetExtension
      (ReturnsAndCollectionLaw.resolve (salesBudgetExtensionRule c.label) x) _ (salesBudgetExtension_cases c.label x)
  | .publicTaxWarrant x => ByText.fromRule .publicTaxWarrant
      (ReturnsAndCollectionLaw.resolve (publicTaxWarrantRule c.label) x) _ (publicTaxWarrant_cases c.label x)
  | .taxWarrantExpense x => ByText.fromRule .taxWarrantExpense
      (ReturnsAndCollectionLaw.resolve (taxWarrantExpenseRule c.label) x) _ (taxWarrantExpense_cases c.label x)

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
end TaxLaw.StateProcedureCalamityReliefLaw

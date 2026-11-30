import TaxLaw.EnactExciseReimbursement
import TaxLaw.EnactExciseSecurity
import TaxLaw.EnactExpense
import TaxLaw.EnactFirmPartner
import TaxLaw.EnactFringe
import TaxLaw.EnactFuelSale
import TaxLaw.EnactFuelSaleFromCA_7301
import TaxLaw.EnactFuelSaleFromCA_9258
import TaxLaw.EnactGST
import TaxLaw.EnactHealthPay
import TaxLaw.SectionDecisionsEnactExciseReimbursementTexts
namespace TaxLaw.SectionDecisionsEnactExciseReimbursementLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactExciseReimbursement (facts : EnactExciseReimbursementInput)
  | enactExciseSecurity (facts : EnactExciseSecurityInput)
  | enactExpense (facts : EnactExpenseInput)
  | enactFirmPartner (facts : EnactFirmPartnerInput)
  | enactFringe (facts : EnactFringeInput)
  | enactFuelSale (facts : EnactFuelSaleInput)
  | enactFuelSaleFromCA_7301 (facts : EnactFuelSaleFromCA_7301Input)
  | enactFuelSaleFromCA_9258 (facts : EnactFuelSaleFromCA_9258Input)
  | enactGST (facts : EnactGSTInput)
  | enactHealthPay (facts : EnactHealthPayInput)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactExciseReimbursement (v : Judgments EnactExciseReimbursementValue)
  | enactExciseSecurity (v : Judgments EnactExciseSecurityValue)
  | enactExpense (v : Judgments EnactExpenseValue)
  | enactFirmPartner (v : Judgments EnactFirmPartnerValue)
  | enactFringe (v : Judgments EnactFringeValue)
  | enactFuelSale (v : Judgments EnactFuelSaleValue)
  | enactFuelSaleFromCA_7301 (v : Judgments EnactFuelSaleFromCA_7301Value)
  | enactFuelSaleFromCA_9258 (v : Judgments EnactFuelSaleFromCA_9258Value)
  | enactGST (v : Judgments EnactGSTValue)
  | enactHealthPay (v : Judgments EnactHealthPayValue)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactExciseReimbursement x => ByText.fromRule .enactExciseReimbursement
      (ReturnsAndCollectionLaw.resolve (enactExciseReimbursementRule c.label) x) _ (enactExciseReimbursement_cases c.label x)
  | .enactExciseSecurity x => ByText.fromRule .enactExciseSecurity
      (ReturnsAndCollectionLaw.resolve (enactExciseSecurityRule c.label) x) _ (enactExciseSecurity_cases c.label x)
  | .enactExpense x => ByText.fromRule .enactExpense
      (ReturnsAndCollectionLaw.resolve (enactExpenseRule c.label) x) _ (enactExpense_cases c.label x)
  | .enactFirmPartner x => ByText.fromRule .enactFirmPartner
      (ReturnsAndCollectionLaw.resolve (enactFirmPartnerRule c.label) x) _ (enactFirmPartner_cases c.label x)
  | .enactFringe x => ByText.fromRule .enactFringe
      (ReturnsAndCollectionLaw.resolve (enactFringeRule c.label) x) _ (enactFringe_cases c.label x)
  | .enactFuelSale x => ByText.fromRule .enactFuelSale
      (ReturnsAndCollectionLaw.resolve (enactFuelSaleRule c.label) x) _ (enactFuelSale_cases c.label x)
  | .enactFuelSaleFromCA_7301 x => ByText.fromRule .enactFuelSaleFromCA_7301
      (ReturnsAndCollectionLaw.resolve (enactFuelSaleFromCA_7301Rule c.label) x) _ (enactFuelSaleFromCA_7301_cases c.label x)
  | .enactFuelSaleFromCA_9258 x => ByText.fromRule .enactFuelSaleFromCA_9258
      (ReturnsAndCollectionLaw.resolve (enactFuelSaleFromCA_9258Rule c.label) x) _ (enactFuelSaleFromCA_9258_cases c.label x)
  | .enactGST x => ByText.fromRule .enactGST
      (ReturnsAndCollectionLaw.resolve (enactGSTRule c.label) x) _ (enactGST_cases c.label x)
  | .enactHealthPay x => ByText.fromRule .enactHealthPay
      (ReturnsAndCollectionLaw.resolve (enactHealthPayRule c.label) x) _ (enactHealthPay_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactExciseReimbursementLaw

import TaxLaw.EnactProceedings
import TaxLaw.EnactProducts
import TaxLaw.EnactRailcars
import TaxLaw.EnactReciprocal
import TaxLaw.EnactRecovery
import TaxLaw.EnactRedress
import TaxLaw.EnactRegistration
import TaxLaw.EnactRelief
import TaxLaw.EnactResidency
import TaxLaw.EnactResourceFee
import TaxLaw.EnactRestrictedLand
import TaxLaw.EnactRetailExcise
import TaxLaw.EnactReturnsData
import TaxLaw.EnactRollRepair
import TaxLaw.EnactSALT
import TaxLaw.EnactSaleProceeds
import TaxLaw.EnactSalesAct
import TaxLaw.SectionDecisionsEnactProceedingsTexts
namespace TaxLaw.SectionDecisionsEnactProceedingsLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactProceedings (facts : EnactProceedingsInput)
  | enactProducts (facts : EnactProductsInput)
  | enactRailcars (facts : EnactRailcarsInput)
  | enactReciprocal (facts : EnactReciprocalInput)
  | enactRecovery (facts : EnactRecoveryInput)
  | enactRedress (facts : EnactRedressInput)
  | enactRegistration (facts : EnactRegistrationInput)
  | enactRelief (facts : EnactReliefInput)
  | enactResidency (facts : EnactResidencyInput)
  | enactResourceFee (facts : EnactResourceFeeInput)
  | enactRestrictedLand (facts : EnactRestrictedLandInput)
  | enactRetailExcise (facts : EnactRetailExciseInput)
  | enactReturnsData (facts : EnactReturnsDataInput)
  | enactRollRepair (facts : EnactRollRepairInput)
  | enactSALT (facts : EnactSALTInput)
  | enactSaleProceeds (facts : EnactSaleProceedsInput)
  | enactSalesAct (facts : EnactSalesActInput)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactProceedings (v : Judgments EnactProceedingsValue)
  | enactProducts (v : Judgments EnactProductsValue)
  | enactRailcars (v : Judgments EnactRailcarsValue)
  | enactReciprocal (v : Judgments EnactReciprocalValue)
  | enactRecovery (v : Judgments EnactRecoveryValue)
  | enactRedress (v : Judgments EnactRedressValue)
  | enactRegistration (v : Judgments EnactRegistrationValue)
  | enactRelief (v : Judgments EnactReliefValue)
  | enactResidency (v : Judgments EnactResidencyValue)
  | enactResourceFee (v : Judgments EnactResourceFeeValue)
  | enactRestrictedLand (v : Judgments EnactRestrictedLandValue)
  | enactRetailExcise (v : Judgments EnactRetailExciseValue)
  | enactReturnsData (v : Judgments EnactReturnsDataValue)
  | enactRollRepair (v : Judgments EnactRollRepairValue)
  | enactSALT (v : Judgments EnactSALTValue)
  | enactSaleProceeds (v : Judgments EnactSaleProceedsValue)
  | enactSalesAct (v : Judgments EnactSalesActValue)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactProceedings x => ByText.fromRule .enactProceedings
      (ReturnsAndCollectionLaw.resolve (enactProceedingsRule c.label) x) _ (enactProceedings_cases c.label x)
  | .enactProducts x => ByText.fromRule .enactProducts
      (ReturnsAndCollectionLaw.resolve (enactProductsRule c.label) x) _ (enactProducts_cases c.label x)
  | .enactRailcars x => ByText.fromRule .enactRailcars
      (ReturnsAndCollectionLaw.resolve (enactRailcarsRule c.label) x) _ (enactRailcars_cases c.label x)
  | .enactReciprocal x => ByText.fromRule .enactReciprocal
      (ReturnsAndCollectionLaw.resolve (enactReciprocalRule c.label) x) _ (enactReciprocal_cases c.label x)
  | .enactRecovery x => ByText.fromRule .enactRecovery
      (ReturnsAndCollectionLaw.resolve (enactRecoveryRule c.label) x) _ (enactRecovery_cases c.label x)
  | .enactRedress x => ByText.fromRule .enactRedress
      (ReturnsAndCollectionLaw.resolve (enactRedressRule c.label) x) _ (enactRedress_cases c.label x)
  | .enactRegistration x => ByText.fromRule .enactRegistration
      (ReturnsAndCollectionLaw.resolve (enactRegistrationRule c.label) x) _ (enactRegistration_cases c.label x)
  | .enactRelief x => ByText.fromRule .enactRelief
      (ReturnsAndCollectionLaw.resolve (enactReliefRule c.label) x) _ (enactRelief_cases c.label x)
  | .enactResidency x => ByText.fromRule .enactResidency
      (ReturnsAndCollectionLaw.resolve (enactResidencyRule c.label) x) _ (enactResidency_cases c.label x)
  | .enactResourceFee x => ByText.fromRule .enactResourceFee
      (ReturnsAndCollectionLaw.resolve (enactResourceFeeRule c.label) x) _ (enactResourceFee_cases c.label x)
  | .enactRestrictedLand x => ByText.fromRule .enactRestrictedLand
      (ReturnsAndCollectionLaw.resolve (enactRestrictedLandRule c.label) x) _ (enactRestrictedLand_cases c.label x)
  | .enactRetailExcise x => ByText.fromRule .enactRetailExcise
      (ReturnsAndCollectionLaw.resolve (enactRetailExciseRule c.label) x) _ (enactRetailExcise_cases c.label x)
  | .enactReturnsData x => ByText.fromRule .enactReturnsData
      (ReturnsAndCollectionLaw.resolve (enactReturnsDataRule c.label) x) _ (enactReturnsData_cases c.label x)
  | .enactRollRepair x => ByText.fromRule .enactRollRepair
      (ReturnsAndCollectionLaw.resolve (enactRollRepairRule c.label) x) _ (enactRollRepair_cases c.label x)
  | .enactSALT x => ByText.fromRule .enactSALT
      (ReturnsAndCollectionLaw.resolve (enactSALTRule c.label) x) _ (enactSALT_cases c.label x)
  | .enactSaleProceeds x => ByText.fromRule .enactSaleProceeds
      (ReturnsAndCollectionLaw.resolve (enactSaleProceedsRule c.label) x) _ (enactSaleProceeds_cases c.label x)
  | .enactSalesAct x => ByText.fromRule .enactSalesAct
      (ReturnsAndCollectionLaw.resolve (enactSalesActRule c.label) x) _ (enactSalesAct_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactProceedingsLaw

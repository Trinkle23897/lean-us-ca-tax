import TaxLaw.EnactShops
import TaxLaw.EnactShopsFromCA_6386
import TaxLaw.EnactSmallFirm
import TaxLaw.EnactSourced
import TaxLaw.EnactSpecialAssets
import TaxLaw.EnactSpecialExcise
import TaxLaw.EnactStamped
import TaxLaw.EnactStateOwner
import TaxLaw.EnactStateTrade
import TaxLaw.EnactSuccession
import TaxLaw.EnactSupp
import TaxLaw.EnactTaxExempt
import TaxLaw.SectionDecisionsEnactShopsTexts
namespace TaxLaw.SectionDecisionsEnactShopsLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactShops (facts : EnactShopsInput)
  | enactShopsFromCA_6386 (facts : EnactShopsFromCA_6386Input)
  | enactSmallFirm (facts : EnactSmallFirmInput)
  | enactSourced (facts : EnactSourcedInput)
  | enactSpecialAssets (facts : EnactSpecialAssetsInput)
  | enactSpecialExcise (facts : EnactSpecialExciseInput)
  | enactStamped (facts : EnactStampedInput)
  | enactStateOwner (facts : EnactStateOwnerInput)
  | enactStateTrade (facts : EnactStateTradeInput)
  | enactSuccession (facts : EnactSuccessionInput)
  | enactSupp (facts : EnactSuppInput)
  | enactTaxExempt (facts : EnactTaxExemptInput)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactShops (v : Judgments EnactShopsValue)
  | enactShopsFromCA_6386 (v : Judgments EnactShopsFromCA_6386Value)
  | enactSmallFirm (v : Judgments EnactSmallFirmValue)
  | enactSourced (v : Judgments EnactSourcedValue)
  | enactSpecialAssets (v : Judgments EnactSpecialAssetsValue)
  | enactSpecialExcise (v : Judgments EnactSpecialExciseValue)
  | enactStamped (v : Judgments EnactStampedValue)
  | enactStateOwner (v : Judgments EnactStateOwnerValue)
  | enactStateTrade (v : Judgments EnactStateTradeValue)
  | enactSuccession (v : Judgments EnactSuccessionValue)
  | enactSupp (v : Judgments EnactSuppValue)
  | enactTaxExempt (v : Judgments EnactTaxExemptValue)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactShops x => ByText.fromRule .enactShops
      (ReturnsAndCollectionLaw.resolve (enactShopsRule c.label) x) _ (enactShops_cases c.label x)
  | .enactShopsFromCA_6386 x => ByText.fromRule .enactShopsFromCA_6386
      (ReturnsAndCollectionLaw.resolve (enactShopsFromCA_6386Rule c.label) x) _ (enactShopsFromCA_6386_cases c.label x)
  | .enactSmallFirm x => ByText.fromRule .enactSmallFirm
      (ReturnsAndCollectionLaw.resolve (enactSmallFirmRule c.label) x) _ (enactSmallFirm_cases c.label x)
  | .enactSourced x => ByText.fromRule .enactSourced
      (ReturnsAndCollectionLaw.resolve (enactSourcedRule c.label) x) _ (enactSourced_cases c.label x)
  | .enactSpecialAssets x => ByText.fromRule .enactSpecialAssets
      (ReturnsAndCollectionLaw.resolve (enactSpecialAssetsRule c.label) x) _ (enactSpecialAssets_cases c.label x)
  | .enactSpecialExcise x => ByText.fromRule .enactSpecialExcise
      (ReturnsAndCollectionLaw.resolve (enactSpecialExciseRule c.label) x) _ (enactSpecialExcise_cases c.label x)
  | .enactStamped x => ByText.fromRule .enactStamped
      (ReturnsAndCollectionLaw.resolve (enactStampedRule c.label) x) _ (enactStamped_cases c.label x)
  | .enactStateOwner x => ByText.fromRule .enactStateOwner
      (ReturnsAndCollectionLaw.resolve (enactStateOwnerRule c.label) x) _ (enactStateOwner_cases c.label x)
  | .enactStateTrade x => ByText.fromRule .enactStateTrade
      (ReturnsAndCollectionLaw.resolve (enactStateTradeRule c.label) x) _ (enactStateTrade_cases c.label x)
  | .enactSuccession x => ByText.fromRule .enactSuccession
      (ReturnsAndCollectionLaw.resolve (enactSuccessionRule c.label) x) _ (enactSuccession_cases c.label x)
  | .enactSupp x => ByText.fromRule .enactSupp
      (ReturnsAndCollectionLaw.resolve (enactSuppRule c.label) x) _ (enactSupp_cases c.label x)
  | .enactTaxExempt x => ByText.fromRule .enactTaxExempt
      (ReturnsAndCollectionLaw.resolve (enactTaxExemptRule c.label) x) _ (enactTaxExempt_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactShopsLaw

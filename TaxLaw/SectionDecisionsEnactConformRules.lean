import TaxLaw.EnactConform
import TaxLaw.EnactConformFromCA_23039
import TaxLaw.EnactCountyDeferral
import TaxLaw.EnactCountyEqualization
import TaxLaw.EnactCountyMarket
import TaxLaw.EnactDataSharing
import TaxLaw.EnactDefaultSale
import TaxLaw.EnactDisaster
import TaxLaw.EnactDisposition
import TaxLaw.EnactDisputes
import TaxLaw.SectionDecisionsEnactConformTexts
namespace TaxLaw.SectionDecisionsEnactConformLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactConform (facts : EnactConformInput)
  | enactConformFromCA_23039 (facts : EnactConformFromCA_23039Input)
  | enactCountyDeferral (facts : EnactCountyDeferralInput)
  | enactCountyEqualization (facts : EnactCountyEqualizationInput)
  | enactCountyMarket (facts : EnactCountyMarketInput)
  | enactDataSharing (facts : EnactDataSharingInput)
  | enactDefaultSale (facts : EnactDefaultSaleInput)
  | enactDisaster (facts : EnactDisasterInput)
  | enactDisposition (facts : EnactDispositionInput)
  | enactDisputes (facts : EnactDisputesInput)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactConform (v : Judgments EnactConformValue)
  | enactConformFromCA_23039 (v : Judgments EnactConformFromCA_23039Value)
  | enactCountyDeferral (v : Judgments EnactCountyDeferralValue)
  | enactCountyEqualization (v : Judgments EnactCountyEqualizationValue)
  | enactCountyMarket (v : Judgments EnactCountyMarketValue)
  | enactDataSharing (v : Judgments EnactDataSharingValue)
  | enactDefaultSale (v : Judgments EnactDefaultSaleValue)
  | enactDisaster (v : Judgments EnactDisasterValue)
  | enactDisposition (v : Judgments EnactDispositionValue)
  | enactDisputes (v : Judgments EnactDisputesValue)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactConform x => ByText.fromRule .enactConform
      (ReturnsAndCollectionLaw.resolve (enactConformRule c.label) x) _ (enactConform_cases c.label x)
  | .enactConformFromCA_23039 x => ByText.fromRule .enactConformFromCA_23039
      (ReturnsAndCollectionLaw.resolve (enactConformFromCA_23039Rule c.label) x) _ (enactConformFromCA_23039_cases c.label x)
  | .enactCountyDeferral x => ByText.fromRule .enactCountyDeferral
      (ReturnsAndCollectionLaw.resolve (enactCountyDeferralRule c.label) x) _ (enactCountyDeferral_cases c.label x)
  | .enactCountyEqualization x => ByText.fromRule .enactCountyEqualization
      (ReturnsAndCollectionLaw.resolve (enactCountyEqualizationRule c.label) x) _ (enactCountyEqualization_cases c.label x)
  | .enactCountyMarket x => ByText.fromRule .enactCountyMarket
      (ReturnsAndCollectionLaw.resolve (enactCountyMarketRule c.label) x) _ (enactCountyMarket_cases c.label x)
  | .enactDataSharing x => ByText.fromRule .enactDataSharing
      (ReturnsAndCollectionLaw.resolve (enactDataSharingRule c.label) x) _ (enactDataSharing_cases c.label x)
  | .enactDefaultSale x => ByText.fromRule .enactDefaultSale
      (ReturnsAndCollectionLaw.resolve (enactDefaultSaleRule c.label) x) _ (enactDefaultSale_cases c.label x)
  | .enactDisaster x => ByText.fromRule .enactDisaster
      (ReturnsAndCollectionLaw.resolve (enactDisasterRule c.label) x) _ (enactDisaster_cases c.label x)
  | .enactDisposition x => ByText.fromRule .enactDisposition
      (ReturnsAndCollectionLaw.resolve (enactDispositionRule c.label) x) _ (enactDisposition_cases c.label x)
  | .enactDisputes x => ByText.fromRule .enactDisputes
      (ReturnsAndCollectionLaw.resolve (enactDisputesRule c.label) x) _ (enactDisputes_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactConformLaw

import TaxLaw.EnactHistoricalLevies
import TaxLaw.EnactImprovement
import TaxLaw.EnactIncentives
import TaxLaw.EnactInsurers
import TaxLaw.EnactInsurersFromCA_12832
import TaxLaw.EnactInterest
import TaxLaw.EnactInternational
import TaxLaw.EnactLeases
import TaxLaw.EnactLegacy
import TaxLaw.EnactLegacyFromCA_13820_13
import TaxLaw.SectionDecisionsEnactHistoricalLeviesTexts
namespace TaxLaw.SectionDecisionsEnactHistoricalLeviesLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactHistoricalLevies (facts : EnactHistoricalLeviesInput)
  | enactImprovement (facts : EnactImprovementInput)
  | enactIncentives (facts : EnactIncentivesInput)
  | enactInsurers (facts : EnactInsurersInput)
  | enactInsurersFromCA_12832 (facts : EnactInsurersFromCA_12832Input)
  | enactInterest (facts : EnactInterestInput)
  | enactInternational (facts : EnactInternationalInput)
  | enactLeases (facts : EnactLeasesInput)
  | enactLegacy (facts : EnactLegacyInput)
  | enactLegacyFromCA_13820_13 (facts : EnactLegacyFromCA_13820_13Input)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactHistoricalLevies (v : Judgments EnactHistoricalLeviesValue)
  | enactImprovement (v : Judgments EnactImprovementValue)
  | enactIncentives (v : Judgments EnactIncentivesValue)
  | enactInsurers (v : Judgments EnactInsurersValue)
  | enactInsurersFromCA_12832 (v : Judgments EnactInsurersFromCA_12832Value)
  | enactInterest (v : Judgments EnactInterestValue)
  | enactInternational (v : Judgments EnactInternationalValue)
  | enactLeases (v : Judgments EnactLeasesValue)
  | enactLegacy (v : Judgments EnactLegacyValue)
  | enactLegacyFromCA_13820_13 (v : Judgments EnactLegacyFromCA_13820_13Value)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactHistoricalLevies x => ByText.fromRule .enactHistoricalLevies
      (ReturnsAndCollectionLaw.resolve (enactHistoricalLeviesRule c.label) x) _ (enactHistoricalLevies_cases c.label x)
  | .enactImprovement x => ByText.fromRule .enactImprovement
      (ReturnsAndCollectionLaw.resolve (enactImprovementRule c.label) x) _ (enactImprovement_cases c.label x)
  | .enactIncentives x => ByText.fromRule .enactIncentives
      (ReturnsAndCollectionLaw.resolve (enactIncentivesRule c.label) x) _ (enactIncentives_cases c.label x)
  | .enactInsurers x => ByText.fromRule .enactInsurers
      (ReturnsAndCollectionLaw.resolve (enactInsurersRule c.label) x) _ (enactInsurers_cases c.label x)
  | .enactInsurersFromCA_12832 x => ByText.fromRule .enactInsurersFromCA_12832
      (ReturnsAndCollectionLaw.resolve (enactInsurersFromCA_12832Rule c.label) x) _ (enactInsurersFromCA_12832_cases c.label x)
  | .enactInterest x => ByText.fromRule .enactInterest
      (ReturnsAndCollectionLaw.resolve (enactInterestRule c.label) x) _ (enactInterest_cases c.label x)
  | .enactInternational x => ByText.fromRule .enactInternational
      (ReturnsAndCollectionLaw.resolve (enactInternationalRule c.label) x) _ (enactInternational_cases c.label x)
  | .enactLeases x => ByText.fromRule .enactLeases
      (ReturnsAndCollectionLaw.resolve (enactLeasesRule c.label) x) _ (enactLeases_cases c.label x)
  | .enactLegacy x => ByText.fromRule .enactLegacy
      (ReturnsAndCollectionLaw.resolve (enactLegacyRule c.label) x) _ (enactLegacy_cases c.label x)
  | .enactLegacyFromCA_13820_13 x => ByText.fromRule .enactLegacyFromCA_13820_13
      (ReturnsAndCollectionLaw.resolve (enactLegacyFromCA_13820_13Rule c.label) x) _ (enactLegacyFromCA_13820_13_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactHistoricalLeviesLaw

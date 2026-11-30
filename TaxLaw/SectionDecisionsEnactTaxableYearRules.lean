import TaxLaw.EnactTaxableYear
import TaxLaw.EnactTelephone
import TaxLaw.EnactTitle
import TaxLaw.EnactTobaccoLaw
import TaxLaw.EnactTraderRights
import TaxLaw.EnactTransport
import TaxLaw.EnactTrustIncome
import TaxLaw.EnactUnsecuredBooks
import TaxLaw.EnactUtilities
import TaxLaw.EnactVehicleFlow
import TaxLaw.EnactWeather
import TaxLaw.EnactWelfareLand
import TaxLaw.EnactWithheld
import TaxLaw.SectionDecisionsEnactTaxableYearTexts
namespace TaxLaw.SectionDecisionsEnactTaxableYearLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactTaxableYear (facts : EnactTaxableYearInput)
  | enactTelephone (facts : EnactTelephoneInput)
  | enactTitle (facts : EnactTitleInput)
  | enactTobaccoLaw (facts : EnactTobaccoLawInput)
  | enactTraderRights (facts : EnactTraderRightsInput)
  | enactTransport (facts : EnactTransportInput)
  | enactTrustIncome (facts : EnactTrustIncomeInput)
  | enactUnsecuredBooks (facts : EnactUnsecuredBooksInput)
  | enactUtilities (facts : EnactUtilitiesInput)
  | enactVehicleFlow (facts : EnactVehicleFlowInput)
  | enactWeather (facts : EnactWeatherInput)
  | enactWelfareLand (facts : EnactWelfareLandInput)
  | enactWithheld (facts : EnactWithheldInput)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactTaxableYear (v : Judgments EnactTaxableYearValue)
  | enactTelephone (v : Judgments EnactTelephoneValue)
  | enactTitle (v : Judgments EnactTitleValue)
  | enactTobaccoLaw (v : Judgments EnactTobaccoLawValue)
  | enactTraderRights (v : Judgments EnactTraderRightsValue)
  | enactTransport (v : Judgments EnactTransportValue)
  | enactTrustIncome (v : Judgments EnactTrustIncomeValue)
  | enactUnsecuredBooks (v : Judgments EnactUnsecuredBooksValue)
  | enactUtilities (v : Judgments EnactUtilitiesValue)
  | enactVehicleFlow (v : Judgments EnactVehicleFlowValue)
  | enactWeather (v : Judgments EnactWeatherValue)
  | enactWelfareLand (v : Judgments EnactWelfareLandValue)
  | enactWithheld (v : Judgments EnactWithheldValue)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactTaxableYear x => ByText.fromRule .enactTaxableYear
      (ReturnsAndCollectionLaw.resolve (enactTaxableYearRule c.label) x) _ (enactTaxableYear_cases c.label x)
  | .enactTelephone x => ByText.fromRule .enactTelephone
      (ReturnsAndCollectionLaw.resolve (enactTelephoneRule c.label) x) _ (enactTelephone_cases c.label x)
  | .enactTitle x => ByText.fromRule .enactTitle
      (ReturnsAndCollectionLaw.resolve (enactTitleRule c.label) x) _ (enactTitle_cases c.label x)
  | .enactTobaccoLaw x => ByText.fromRule .enactTobaccoLaw
      (ReturnsAndCollectionLaw.resolve (enactTobaccoLawRule c.label) x) _ (enactTobaccoLaw_cases c.label x)
  | .enactTraderRights x => ByText.fromRule .enactTraderRights
      (ReturnsAndCollectionLaw.resolve (enactTraderRightsRule c.label) x) _ (enactTraderRights_cases c.label x)
  | .enactTransport x => ByText.fromRule .enactTransport
      (ReturnsAndCollectionLaw.resolve (enactTransportRule c.label) x) _ (enactTransport_cases c.label x)
  | .enactTrustIncome x => ByText.fromRule .enactTrustIncome
      (ReturnsAndCollectionLaw.resolve (enactTrustIncomeRule c.label) x) _ (enactTrustIncome_cases c.label x)
  | .enactUnsecuredBooks x => ByText.fromRule .enactUnsecuredBooks
      (ReturnsAndCollectionLaw.resolve (enactUnsecuredBooksRule c.label) x) _ (enactUnsecuredBooks_cases c.label x)
  | .enactUtilities x => ByText.fromRule .enactUtilities
      (ReturnsAndCollectionLaw.resolve (enactUtilitiesRule c.label) x) _ (enactUtilities_cases c.label x)
  | .enactVehicleFlow x => ByText.fromRule .enactVehicleFlow
      (ReturnsAndCollectionLaw.resolve (enactVehicleFlowRule c.label) x) _ (enactVehicleFlow_cases c.label x)
  | .enactWeather x => ByText.fromRule .enactWeather
      (ReturnsAndCollectionLaw.resolve (enactWeatherRule c.label) x) _ (enactWeather_cases c.label x)
  | .enactWelfareLand x => ByText.fromRule .enactWelfareLand
      (ReturnsAndCollectionLaw.resolve (enactWelfareLandRule c.label) x) _ (enactWelfareLand_cases c.label x)
  | .enactWithheld x => ByText.fromRule .enactWithheld
      (ReturnsAndCollectionLaw.resolve (enactWithheldRule c.label) x) _ (enactWithheld_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactTaxableYearLaw

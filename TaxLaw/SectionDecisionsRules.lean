import TaxLaw.EnactAccounts
import TaxLaw.EnactAgencyFunds
import TaxLaw.EnactAlcoholLaw
import TaxLaw.EnactAlcoholLawFromUS_5413
import TaxLaw.EnactAlcoholLawFromUS_5663
import TaxLaw.EnactAllot
import TaxLaw.EnactAlt
import TaxLaw.EnactAssetSitus
import TaxLaw.EnactAssets
import TaxLaw.EnactBaseYear
import TaxLaw.EnactBillPayment
import TaxLaw.EnactBoardRoll
import TaxLaw.EnactCharity
import TaxLaw.EnactCharityDuty
import TaxLaw.EnactCheckoff
import TaxLaw.EnactCivicProperty
import TaxLaw.EnactCompanyLife
import TaxLaw.SectionDecisionsTexts
namespace TaxLaw.SectionDecisionsLaw
open Lean
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactAccounts (facts : EnactAccountsInput)
  | enactAgencyFunds (facts : EnactAgencyFundsInput)
  | enactAlcoholLaw (facts : EnactAlcoholLawInput)
  | enactAlcoholLawFromUS_5413 (facts : EnactAlcoholLawFromUS_5413Input)
  | enactAlcoholLawFromUS_5663 (facts : EnactAlcoholLawFromUS_5663Input)
  | enactAllot (facts : EnactAllotInput)
  | enactAlt (facts : EnactAltInput)
  | enactAssetSitus (facts : EnactAssetSitusInput)
  | enactAssets (facts : EnactAssetsInput)
  | enactBaseYear (facts : EnactBaseYearInput)
  | enactBillPayment (facts : EnactBillPaymentInput)
  | enactBoardRoll (facts : EnactBoardRollInput)
  | enactCharity (facts : EnactCharityInput)
  | enactCharityDuty (facts : EnactCharityDutyInput)
  | enactCheckoff (facts : EnactCheckoffInput)
  | enactCivicProperty (facts : EnactCivicPropertyInput)
  | enactCompanyLife (facts : EnactCompanyLifeInput)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactAccounts (v : Judgments EnactAccountsValue)
  | enactAgencyFunds (v : Judgments EnactAgencyFundsValue)
  | enactAlcoholLaw (v : Judgments EnactAlcoholLawValue)
  | enactAlcoholLawFromUS_5413 (v : Judgments EnactAlcoholLawFromUS_5413Value)
  | enactAlcoholLawFromUS_5663 (v : Judgments EnactAlcoholLawFromUS_5663Value)
  | enactAllot (v : Judgments EnactAllotValue)
  | enactAlt (v : Judgments EnactAltValue)
  | enactAssetSitus (v : Judgments EnactAssetSitusValue)
  | enactAssets (v : Judgments EnactAssetsValue)
  | enactBaseYear (v : Judgments EnactBaseYearValue)
  | enactBillPayment (v : Judgments EnactBillPaymentValue)
  | enactBoardRoll (v : Judgments EnactBoardRollValue)
  | enactCharity (v : Judgments EnactCharityValue)
  | enactCharityDuty (v : Judgments EnactCharityDutyValue)
  | enactCheckoff (v : Judgments EnactCheckoffValue)
  | enactCivicProperty (v : Judgments EnactCivicPropertyValue)
  | enactCompanyLife (v : Judgments EnactCompanyLifeValue)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactAccounts x => ByText.fromRule .enactAccounts
      (ReturnsAndCollectionLaw.resolve (enactAccountsRule c.label) x) _ (enactAccounts_cases c.label x)
  | .enactAgencyFunds x => ByText.fromRule .enactAgencyFunds
      (ReturnsAndCollectionLaw.resolve (enactAgencyFundsRule c.label) x) _ (enactAgencyFunds_cases c.label x)
  | .enactAlcoholLaw x => ByText.fromRule .enactAlcoholLaw
      (ReturnsAndCollectionLaw.resolve (enactAlcoholLawRule c.label) x) _ (enactAlcoholLaw_cases c.label x)
  | .enactAlcoholLawFromUS_5413 x => ByText.fromRule .enactAlcoholLawFromUS_5413
      (ReturnsAndCollectionLaw.resolve (enactAlcoholLawFromUS_5413Rule c.label) x) _ (enactAlcoholLawFromUS_5413_cases c.label x)
  | .enactAlcoholLawFromUS_5663 x => ByText.fromRule .enactAlcoholLawFromUS_5663
      (ReturnsAndCollectionLaw.resolve (enactAlcoholLawFromUS_5663Rule c.label) x) _ (enactAlcoholLawFromUS_5663_cases c.label x)
  | .enactAllot x => ByText.fromRule .enactAllot
      (ReturnsAndCollectionLaw.resolve (enactAllotRule c.label) x) _ (enactAllot_cases c.label x)
  | .enactAlt x => ByText.fromRule .enactAlt
      (ReturnsAndCollectionLaw.resolve (enactAltRule c.label) x) _ (enactAlt_cases c.label x)
  | .enactAssetSitus x => ByText.fromRule .enactAssetSitus
      (ReturnsAndCollectionLaw.resolve (enactAssetSitusRule c.label) x) _ (enactAssetSitus_cases c.label x)
  | .enactAssets x => ByText.fromRule .enactAssets
      (ReturnsAndCollectionLaw.resolve (enactAssetsRule c.label) x) _ (enactAssets_cases c.label x)
  | .enactBaseYear x => ByText.fromRule .enactBaseYear
      (ReturnsAndCollectionLaw.resolve (enactBaseYearRule c.label) x) _ (enactBaseYear_cases c.label x)
  | .enactBillPayment x => ByText.fromRule .enactBillPayment
      (ReturnsAndCollectionLaw.resolve (enactBillPaymentRule c.label) x) _ (enactBillPayment_cases c.label x)
  | .enactBoardRoll x => ByText.fromRule .enactBoardRoll
      (ReturnsAndCollectionLaw.resolve (enactBoardRollRule c.label) x) _ (enactBoardRoll_cases c.label x)
  | .enactCharity x => ByText.fromRule .enactCharity
      (ReturnsAndCollectionLaw.resolve (enactCharityRule c.label) x) _ (enactCharity_cases c.label x)
  | .enactCharityDuty x => ByText.fromRule .enactCharityDuty
      (ReturnsAndCollectionLaw.resolve (enactCharityDutyRule c.label) x) _ (enactCharityDuty_cases c.label x)
  | .enactCheckoff x => ByText.fromRule .enactCheckoff
      (ReturnsAndCollectionLaw.resolve (enactCheckoffRule c.label) x) _ (enactCheckoff_cases c.label x)
  | .enactCivicProperty x => ByText.fromRule .enactCivicProperty
      (ReturnsAndCollectionLaw.resolve (enactCivicPropertyRule c.label) x) _ (enactCivicProperty_cases c.label x)
  | .enactCompanyLife x => ByText.fromRule .enactCompanyLife
      (ReturnsAndCollectionLaw.resolve (enactCompanyLifeRule c.label) x) _ (enactCompanyLife_cases c.label x)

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
end TaxLaw.SectionDecisionsLaw

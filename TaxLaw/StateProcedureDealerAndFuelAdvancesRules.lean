import TaxLaw.JeopardyAndWeeklyFuel
import TaxLaw.PrepaymentsAndElectronicRemittance
import TaxLaw.SecurityAndTradeLicenses
import TaxLaw.StateProcedureDealerAndFuelAdvancesTexts
namespace TaxLaw.StateProcedureDealerAndFuelAdvancesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | dealerAndFuelAdvances (facts : DealerAndFuelAdvancesQuestion)
  | electronicAndAdvancePayment (facts : ElectronicAndAdvancePaymentQuestion)
  | salesElectronicFiling (facts : SalesElectronicFilingQuestion)
  | complianceCollateral (facts : ComplianceCollateralQuestion)
  | collateralAtCessation (facts : CollateralAtCessationQuestion)
  | deferredStampSecurity (facts : DeferredStampSecurityQuestion)
  | regulatedTradeBonds (facts : RegulatedTradeBondsQuestion)
  | tobaccoLicense (facts : TobaccoLicenseQuestion)
  | alcoholTaxPermits (facts : AlcoholTaxPermitsQuestion)
  | urgentCollectionAssessment (facts : UrgentCollectionAssessmentQuestion)
  | urgentPetition (facts : UrgentPetitionQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | dealerAndFuelAdvances (v : Judgments Effect)
  | electronicAndAdvancePayment (v : Judgments Effect)
  | salesElectronicFiling (v : Judgments Effect)
  | complianceCollateral (v : Judgments Effect)
  | collateralAtCessation (v : Judgments Effect)
  | deferredStampSecurity (v : Judgments Effect)
  | regulatedTradeBonds (v : Judgments Effect)
  | tobaccoLicense (v : Judgments Effect)
  | alcoholTaxPermits (v : Judgments Effect)
  | urgentCollectionAssessment (v : Judgments Effect)
  | urgentPetition (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .dealerAndFuelAdvances x => ByText.fromRule .dealerAndFuelAdvances
      (ReturnsAndCollectionLaw.resolve (dealerAndFuelAdvancesRule c.label) x) _ (dealerAndFuelAdvances_cases c.label x)
  | .electronicAndAdvancePayment x => ByText.fromRule .electronicAndAdvancePayment
      (ReturnsAndCollectionLaw.resolve (electronicAndAdvancePaymentRule c.label) x) _ (electronicAndAdvancePayment_cases c.label x)
  | .salesElectronicFiling x => ByText.fromRule .salesElectronicFiling
      (ReturnsAndCollectionLaw.resolve (salesElectronicFilingRule c.label) x) _ (salesElectronicFiling_cases c.label x)
  | .complianceCollateral x => ByText.fromRule .complianceCollateral
      (ReturnsAndCollectionLaw.resolve (complianceCollateralRule c.label) x) _ (complianceCollateral_cases c.label x)
  | .collateralAtCessation x => ByText.fromRule .collateralAtCessation
      (ReturnsAndCollectionLaw.resolve (collateralAtCessationRule c.label) x) _ (collateralAtCessation_cases c.label x)
  | .deferredStampSecurity x => ByText.fromRule .deferredStampSecurity
      (ReturnsAndCollectionLaw.resolve (deferredStampSecurityRule c.label) x) _ (deferredStampSecurity_cases c.label x)
  | .regulatedTradeBonds x => ByText.fromRule .regulatedTradeBonds
      (ReturnsAndCollectionLaw.resolve (regulatedTradeBondsRule c.label) x) _ (regulatedTradeBonds_cases c.label x)
  | .tobaccoLicense x => ByText.fromRule .tobaccoLicense
      (ReturnsAndCollectionLaw.resolve (tobaccoLicenseRule c.label) x) _ (tobaccoLicense_cases c.label x)
  | .alcoholTaxPermits x => ByText.fromRule .alcoholTaxPermits
      (ReturnsAndCollectionLaw.resolve (alcoholTaxPermitsRule c.label) x) _ (alcoholTaxPermits_cases c.label x)
  | .urgentCollectionAssessment x => ByText.fromRule .urgentCollectionAssessment
      (ReturnsAndCollectionLaw.resolve (urgentCollectionAssessmentRule c.label) x) _ (urgentCollectionAssessment_cases c.label x)
  | .urgentPetition x => ByText.fromRule .urgentPetition
      (ReturnsAndCollectionLaw.resolve (urgentPetitionRule c.label) x) _ (urgentPetition_cases c.label x)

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
end TaxLaw.StateProcedureDealerAndFuelAdvancesLaw

import TaxLaw.CollectionFromThirdParties
import TaxLaw.LiensAndTaxJudgments
import TaxLaw.StateProcedureFuelLienPriorityTexts
import TaxLaw.TaxAuctionsAndSeizures
namespace TaxLaw.StateProcedureFuelLienPriorityLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | fuelLienPriority (facts : FuelLienPriorityQuestion)
  | railLienPriority (facts : RailLienPriorityQuestion)
  | grantorTrustTaxLien (facts : GrantorTrustTaxLienQuestion)
  | courtTaxCertificate (facts : CourtTaxCertificateQuestion)
  | countyTaxJudgment (facts : CountyTaxJudgmentQuestion)
  | propertyReleasePowers (facts : PropertyReleasePowersQuestion)
  | collateralReview (facts : CollateralReviewQuestion)
  | restrainedAccounts (facts : RestrainedAccountsQuestion)
  | leviesOnPayments (facts : LeviesOnPaymentsQuestion)
  | authorityToSellProperty (facts : AuthorityToSellPropertyQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | fuelLienPriority (v : Judgments Effect)
  | railLienPriority (v : Judgments Effect)
  | grantorTrustTaxLien (v : Judgments Effect)
  | courtTaxCertificate (v : Judgments Effect)
  | countyTaxJudgment (v : Judgments Effect)
  | propertyReleasePowers (v : Judgments Effect)
  | collateralReview (v : Judgments Effect)
  | restrainedAccounts (v : Judgments Effect)
  | leviesOnPayments (v : Judgments Effect)
  | authorityToSellProperty (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .fuelLienPriority x => ByText.fromRule .fuelLienPriority
      (ReturnsAndCollectionLaw.resolve (fuelLienPriorityRule c.label) x) _ (fuelLienPriority_cases c.label x)
  | .railLienPriority x => ByText.fromRule .railLienPriority
      (ReturnsAndCollectionLaw.resolve (railLienPriorityRule c.label) x) _ (railLienPriority_cases c.label x)
  | .grantorTrustTaxLien x => ByText.fromRule .grantorTrustTaxLien
      (ReturnsAndCollectionLaw.resolve (grantorTrustTaxLienRule c.label) x) _ (grantorTrustTaxLien_cases c.label x)
  | .courtTaxCertificate x => ByText.fromRule .courtTaxCertificate
      (ReturnsAndCollectionLaw.resolve (courtTaxCertificateRule c.label) x) _ (courtTaxCertificate_cases c.label x)
  | .countyTaxJudgment x => ByText.fromRule .countyTaxJudgment
      (ReturnsAndCollectionLaw.resolve (countyTaxJudgmentRule c.label) x) _ (countyTaxJudgment_cases c.label x)
  | .propertyReleasePowers x => ByText.fromRule .propertyReleasePowers
      (ReturnsAndCollectionLaw.resolve (propertyReleasePowersRule c.label) x) _ (propertyReleasePowers_cases c.label x)
  | .collateralReview x => ByText.fromRule .collateralReview
      (ReturnsAndCollectionLaw.resolve (collateralReviewRule c.label) x) _ (collateralReview_cases c.label x)
  | .restrainedAccounts x => ByText.fromRule .restrainedAccounts
      (ReturnsAndCollectionLaw.resolve (restrainedAccountsRule c.label) x) _ (restrainedAccounts_cases c.label x)
  | .leviesOnPayments x => ByText.fromRule .leviesOnPayments
      (ReturnsAndCollectionLaw.resolve (leviesOnPaymentsRule c.label) x) _ (leviesOnPayments_cases c.label x)
  | .authorityToSellProperty x => ByText.fromRule .authorityToSellProperty
      (ReturnsAndCollectionLaw.resolve (authorityToSellPropertyRule c.label) x) _ (authorityToSellProperty_cases c.label x)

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
end TaxLaw.StateProcedureFuelLienPriorityLaw

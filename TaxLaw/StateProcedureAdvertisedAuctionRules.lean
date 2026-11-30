import TaxLaw.ServiceAndAssessmentTime
import TaxLaw.StateProcedureAdvertisedAuctionTexts
import TaxLaw.TaxAuctionsAndSeizures
namespace TaxLaw.StateProcedureAdvertisedAuctionLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | advertisedAuction (facts : AdvertisedAuctionQuestion)
  | assetsAfterTaxSale (facts : AssetsAfterTaxSaleQuestion)
  | reauctionOfStateProperty (facts : ReauctionOfStatePropertyQuestion)
  | protectedReliefPayment (facts : ProtectedReliefPaymentQuestion)
  | deliveryOfDeterminations (facts : DeliveryOfDeterminationsQuestion)
  | crossReferenceNotice (facts : CrossReferenceNoticeQuestion)
  | assessmentAndExtension (facts : AssessmentAndExtensionQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | advertisedAuction (v : Judgments Effect)
  | assetsAfterTaxSale (v : Judgments Effect)
  | reauctionOfStateProperty (v : Judgments Effect)
  | protectedReliefPayment (v : Judgments Effect)
  | deliveryOfDeterminations (v : Judgments Effect)
  | crossReferenceNotice (v : Judgments Effect)
  | assessmentAndExtension (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .advertisedAuction x => ByText.fromRule .advertisedAuction
      (ReturnsAndCollectionLaw.resolve (advertisedAuctionRule c.label) x) _ (advertisedAuction_cases c.label x)
  | .assetsAfterTaxSale x => ByText.fromRule .assetsAfterTaxSale
      (ReturnsAndCollectionLaw.resolve (assetsAfterTaxSaleRule c.label) x) _ (assetsAfterTaxSale_cases c.label x)
  | .reauctionOfStateProperty x => ByText.fromRule .reauctionOfStateProperty
      (ReturnsAndCollectionLaw.resolve (reauctionOfStatePropertyRule c.label) x) _ (reauctionOfStateProperty_cases c.label x)
  | .protectedReliefPayment x => ByText.fromRule .protectedReliefPayment
      (ReturnsAndCollectionLaw.resolve (protectedReliefPaymentRule c.label) x) _ (protectedReliefPayment_cases c.label x)
  | .deliveryOfDeterminations x => ByText.fromRule .deliveryOfDeterminations
      (ReturnsAndCollectionLaw.resolve (deliveryOfDeterminationsRule c.label) x) _ (deliveryOfDeterminations_cases c.label x)
  | .crossReferenceNotice x => ByText.fromRule .crossReferenceNotice
      (ReturnsAndCollectionLaw.resolve (crossReferenceNoticeRule c.label) x) _ (crossReferenceNotice_cases c.label x)
  | .assessmentAndExtension x => ByText.fromRule .assessmentAndExtension
      (ReturnsAndCollectionLaw.resolve (assessmentAndExtensionRule c.label) x) _ (assessmentAndExtension_cases c.label x)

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
end TaxLaw.StateProcedureAdvertisedAuctionLaw

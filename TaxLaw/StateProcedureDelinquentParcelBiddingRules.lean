import TaxLaw.CountyProceedsAndReceivables
import TaxLaw.CountyTaxDeedsAndAgreements
import TaxLaw.ParcelRefundAndSpecialCharges
import TaxLaw.ReformingAndCancelingAssessments
import TaxLaw.StateProcedureDelinquentParcelBiddingTexts
namespace TaxLaw.StateProcedureDelinquentParcelBiddingLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | delinquentParcelBidding (facts : DelinquentParcelBiddingQuestion)
  | countyAgreementSafeguards (facts : CountyAgreementSafeguardsQuestion)
  | titleAndAgencyReports (facts : TitleAndAgencyReportsQuestion)
  | rescindingParcelSale (facts : RescindingParcelSaleQuestion)
  | offeringTaxCertificates (facts : OfferingTaxCertificatesQuestion)
  | taxSaleTrust (facts : TaxSaleTrustQuestion)
  | advancingCountyTaxes (facts : AdvancingCountyTaxesQuestion)
  | localRollChanges (facts : LocalRollChangesQuestion)
  | wrongParcelRecovery (facts : WrongParcelRecoveryQuestion)
  | localChargeRelief (facts : LocalChargeReliefQuestion)
  | escheatAndPublicLand (facts : EscheatAndPublicLandQuestion)
  | publicParcelTransfers (facts : PublicParcelTransfersQuestion)
  | refundAfterReassessment (facts : RefundAfterReassessmentQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | delinquentParcelBidding (v : Judgments RegionalEffect)
  | countyAgreementSafeguards (v : Judgments RegionalEffect)
  | titleAndAgencyReports (v : Judgments RegionalEffect)
  | rescindingParcelSale (v : Judgments RegionalEffect)
  | offeringTaxCertificates (v : Judgments RegionalEffect)
  | taxSaleTrust (v : Judgments RegionalEffect)
  | advancingCountyTaxes (v : Judgments RegionalEffect)
  | localRollChanges (v : Judgments RegionalEffect)
  | wrongParcelRecovery (v : Judgments RegionalEffect)
  | localChargeRelief (v : Judgments RegionalEffect)
  | escheatAndPublicLand (v : Judgments RegionalEffect)
  | publicParcelTransfers (v : Judgments RegionalEffect)
  | refundAfterReassessment (v : Judgments RegionalEffect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .delinquentParcelBidding x => ByText.fromRule .delinquentParcelBidding
      (ReturnsAndCollectionLaw.resolve (delinquentParcelBiddingRule c.label) x) _ (delinquentParcelBidding_cases c.label x)
  | .countyAgreementSafeguards x => ByText.fromRule .countyAgreementSafeguards
      (ReturnsAndCollectionLaw.resolve (countyAgreementSafeguardsRule c.label) x) _ (countyAgreementSafeguards_cases c.label x)
  | .titleAndAgencyReports x => ByText.fromRule .titleAndAgencyReports
      (ReturnsAndCollectionLaw.resolve (titleAndAgencyReportsRule c.label) x) _ (titleAndAgencyReports_cases c.label x)
  | .rescindingParcelSale x => ByText.fromRule .rescindingParcelSale
      (ReturnsAndCollectionLaw.resolve (rescindingParcelSaleRule c.label) x) _ (rescindingParcelSale_cases c.label x)
  | .offeringTaxCertificates x => ByText.fromRule .offeringTaxCertificates
      (ReturnsAndCollectionLaw.resolve (offeringTaxCertificatesRule c.label) x) _ (offeringTaxCertificates_cases c.label x)
  | .taxSaleTrust x => ByText.fromRule .taxSaleTrust
      (ReturnsAndCollectionLaw.resolve (taxSaleTrustRule c.label) x) _ (taxSaleTrust_cases c.label x)
  | .advancingCountyTaxes x => ByText.fromRule .advancingCountyTaxes
      (ReturnsAndCollectionLaw.resolve (advancingCountyTaxesRule c.label) x) _ (advancingCountyTaxes_cases c.label x)
  | .localRollChanges x => ByText.fromRule .localRollChanges
      (ReturnsAndCollectionLaw.resolve (localRollChangesRule c.label) x) _ (localRollChanges_cases c.label x)
  | .wrongParcelRecovery x => ByText.fromRule .wrongParcelRecovery
      (ReturnsAndCollectionLaw.resolve (wrongParcelRecoveryRule c.label) x) _ (wrongParcelRecovery_cases c.label x)
  | .localChargeRelief x => ByText.fromRule .localChargeRelief
      (ReturnsAndCollectionLaw.resolve (localChargeReliefRule c.label) x) _ (localChargeRelief_cases c.label x)
  | .escheatAndPublicLand x => ByText.fromRule .escheatAndPublicLand
      (ReturnsAndCollectionLaw.resolve (escheatAndPublicLandRule c.label) x) _ (escheatAndPublicLand_cases c.label x)
  | .publicParcelTransfers x => ByText.fromRule .publicParcelTransfers
      (ReturnsAndCollectionLaw.resolve (publicParcelTransfersRule c.label) x) _ (publicParcelTransfers_cases c.label x)
  | .refundAfterReassessment x => ByText.fromRule .refundAfterReassessment
      (ReturnsAndCollectionLaw.resolve (refundAfterReassessmentRule c.label) x) _ (refundAfterReassessment_cases c.label x)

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
end TaxLaw.StateProcedureDelinquentParcelBiddingLaw

import TaxLaw.CaliforniaCreditsOnRetailReturns
import TaxLaw.CaliforniaRetailCollection
import TaxLaw.CaliforniaRetailTaxpayerRights
import TaxLaw.CaliforniaSalesTreasury
import TaxLaw.CountyPowerAndNotice
import TaxLaw.CountyRecoveryOfParcels
import TaxLaw.StateProcedureRetailActRemediesTexts
namespace TaxLaw.StateProcedureRetailActRemediesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | retailActRemedies (facts : RetailActRemediesQuestion)
  | retailActLatePayment (facts : RetailActLatePaymentQuestion)
  | retailRewardCeilings (facts : RetailRewardCeilingsQuestion)
  | liabilityAtSuccession (facts : LiabilityAtSuccessionQuestion)
  | salesCollectionTerms (facts : SalesCollectionTermsQuestion)
  | refundNoticeWaiver (facts : RefundNoticeWaiverQuestion)
  | salesRepaymentRemedies (facts : SalesRepaymentRemediesQuestion)
  | mainStreetRetailElections (facts : MainStreetRetailElectionsQuestion)
  | studioRetailElection (facts : StudioRetailElectionQuestion)
  | stateSalesAccounts (facts : StateSalesAccountsQuestion)
  | historicEventSales (facts : HistoricEventSalesQuestion)
  | motorReceiptDistribution (facts : MotorReceiptDistributionQuestion)
  | countyPartitionOfParcels (facts : CountyPartitionOfParcelsQuestion)
  | parcelLevyAndRedemption (facts : ParcelLevyAndRedemptionQuestion)
  | contactAndCorrection (facts : ContactAndCorrectionQuestion)
  | planForParcelRedemption (facts : PlanForParcelRedemptionQuestion)
  | propertyPaymentRecords (facts : PropertyPaymentRecordsQuestion)
  | parcelSalePower (facts : ParcelSalePowerQuestion)
  | publicationOfDefaults (facts : PublicationOfDefaultsQuestion)
  | mailedAuctionConditions (facts : MailedAuctionConditionsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | retailActRemedies (v : Judgments Effect)
  | retailActLatePayment (v : Judgments Effect)
  | retailRewardCeilings (v : Judgments SalesReward)
  | liabilityAtSuccession (v : Judgments RegionalEffect)
  | salesCollectionTerms (v : Judgments Effect)
  | refundNoticeWaiver (v : Judgments RefundActionResult)
  | salesRepaymentRemedies (v : Judgments RegionalEffect)
  | mainStreetRetailElections (v : Judgments RegionalEffect)
  | studioRetailElection (v : Judgments RegionalEffect)
  | stateSalesAccounts (v : Judgments RegionalEffect)
  | historicEventSales (v : Judgments RegionalEffect)
  | motorReceiptDistribution (v : Judgments RegionalEffect)
  | countyPartitionOfParcels (v : Judgments RegionalEffect)
  | parcelLevyAndRedemption (v : Judgments RegionalEffect)
  | contactAndCorrection (v : Judgments RegionalEffect)
  | planForParcelRedemption (v : Judgments RegionalEffect)
  | propertyPaymentRecords (v : Judgments RegionalEffect)
  | parcelSalePower (v : Judgments RegionalEffect)
  | publicationOfDefaults (v : Judgments RegionalEffect)
  | mailedAuctionConditions (v : Judgments RegionalEffect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .retailActRemedies x => ByText.fromRule .retailActRemedies
      (ReturnsAndCollectionLaw.resolve (retailActRemediesRule c.label) x) _ (retailActRemedies_cases c.label x)
  | .retailActLatePayment x => ByText.fromRule .retailActLatePayment
      (ReturnsAndCollectionLaw.resolve (retailActLatePaymentRule c.label) x) _ (retailActLatePayment_cases c.label x)
  | .retailRewardCeilings x => ByText.fromRule .retailRewardCeilings
      (ReturnsAndCollectionLaw.resolve (retailRewardCeilingsRule c.label) x) _ (retailRewardCeilings_cases c.label x)
  | .liabilityAtSuccession x => ByText.fromRule .liabilityAtSuccession
      (ReturnsAndCollectionLaw.resolve (liabilityAtSuccessionRule c.label) x) _ (liabilityAtSuccession_cases c.label x)
  | .salesCollectionTerms x => ByText.fromRule .salesCollectionTerms
      (ReturnsAndCollectionLaw.resolve (salesCollectionTermsRule c.label) x) _ (salesCollectionTerms_cases c.label x)
  | .refundNoticeWaiver x => ByText.fromRule .refundNoticeWaiver
      (ReturnsAndCollectionLaw.resolve (refundNoticeWaiverRule c.label) x) _ (refundNoticeWaiver_cases c.label x)
  | .salesRepaymentRemedies x => ByText.fromRule .salesRepaymentRemedies
      (ReturnsAndCollectionLaw.resolve (salesRepaymentRemediesRule c.label) x) _ (salesRepaymentRemedies_cases c.label x)
  | .mainStreetRetailElections x => ByText.fromRule .mainStreetRetailElections
      (ReturnsAndCollectionLaw.resolve (mainStreetRetailElectionsRule c.label) x) _ (mainStreetRetailElections_cases c.label x)
  | .studioRetailElection x => ByText.fromRule .studioRetailElection
      (ReturnsAndCollectionLaw.resolve (studioRetailElectionRule c.label) x) _ (studioRetailElection_cases c.label x)
  | .stateSalesAccounts x => ByText.fromRule .stateSalesAccounts
      (ReturnsAndCollectionLaw.resolve (stateSalesAccountsRule c.label) x) _ (stateSalesAccounts_cases c.label x)
  | .historicEventSales x => ByText.fromRule .historicEventSales
      (ReturnsAndCollectionLaw.resolve (historicEventSalesRule c.label) x) _ (historicEventSales_cases c.label x)
  | .motorReceiptDistribution x => ByText.fromRule .motorReceiptDistribution
      (ReturnsAndCollectionLaw.resolve (motorReceiptDistributionRule c.label) x) _ (motorReceiptDistribution_cases c.label x)
  | .countyPartitionOfParcels x => ByText.fromRule .countyPartitionOfParcels
      (ReturnsAndCollectionLaw.resolve (countyPartitionOfParcelsRule c.label) x) _ (countyPartitionOfParcels_cases c.label x)
  | .parcelLevyAndRedemption x => ByText.fromRule .parcelLevyAndRedemption
      (ReturnsAndCollectionLaw.resolve (parcelLevyAndRedemptionRule c.label) x) _ (parcelLevyAndRedemption_cases c.label x)
  | .contactAndCorrection x => ByText.fromRule .contactAndCorrection
      (ReturnsAndCollectionLaw.resolve (contactAndCorrectionRule c.label) x) _ (contactAndCorrection_cases c.label x)
  | .planForParcelRedemption x => ByText.fromRule .planForParcelRedemption
      (ReturnsAndCollectionLaw.resolve (planForParcelRedemptionRule c.label) x) _ (planForParcelRedemption_cases c.label x)
  | .propertyPaymentRecords x => ByText.fromRule .propertyPaymentRecords
      (ReturnsAndCollectionLaw.resolve (propertyPaymentRecordsRule c.label) x) _ (propertyPaymentRecords_cases c.label x)
  | .parcelSalePower x => ByText.fromRule .parcelSalePower
      (ReturnsAndCollectionLaw.resolve (parcelSalePowerRule c.label) x) _ (parcelSalePower_cases c.label x)
  | .publicationOfDefaults x => ByText.fromRule .publicationOfDefaults
      (ReturnsAndCollectionLaw.resolve (publicationOfDefaultsRule c.label) x) _ (publicationOfDefaults_cases c.label x)
  | .mailedAuctionConditions x => ByText.fromRule .mailedAuctionConditions
      (ReturnsAndCollectionLaw.resolve (mailedAuctionConditionsRule c.label) x) _ (mailedAuctionConditions_cases c.label x)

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
end TaxLaw.StateProcedureRetailActRemediesLaw

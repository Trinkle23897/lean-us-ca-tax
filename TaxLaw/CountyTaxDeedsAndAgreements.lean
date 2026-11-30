import TaxLaw.JudgmentOnDeed
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DelinquentParcelBiddingQuestion where
  | ca3692 (facts : BidProcess)
  | ca3692x1 (facts : BidProcess)
  | ca3692x2 (facts : BidProcess)
  | ca3692x3 (facts : BidProcess)
  | ca3693v20224515 (facts : BidProcess)
  | ca3693v20224516 (facts : BidProcess)
  | ca3698 (facts : PriceOfTaxSale)
  | ca3698x5 (facts : PriceOfTaxSale)
  | ca3793x1 (facts : PriceOfTaxSale)
  | ca3698x7 (facts : PriceOfTaxSale)
  | ca3706 (facts : AuctionFinish)
  | ca3706x1 (facts : AuctionFinish)
  | ca3707 (facts : AuctionFinish)
  deriving Repr, ToJson, FromJson

def delinquentParcelBiddingPlan : DelinquentParcelBiddingQuestion → Plan RegionalEffect
  | .ca3692 x => biddingProcedureRows "3692" x
  | .ca3692x1 x => biddingProcedureRows "3692.1" x
  | .ca3692x2 x => biddingProcedureRows "3692.2" x
  | .ca3692x3 x => biddingProcedureRows "3692.3" x
  | .ca3693v20224515 x => biddingTermsRows "CA:3693@RTC3693.20224515" false x
  | .ca3693v20224516 x => biddingTermsRows "CA:3693@RTC3693.20224516" true x
  | .ca3698 x => propertyPriceRows "3698" x
  | .ca3698x5 x => propertyPriceRows "3698.5" x
  | .ca3793x1 x => propertyPriceRows "3793.1" x
  | .ca3698x7 x => propertyPriceRows "3698.7" x
  | .ca3706 x => auctionConclusionRows "3706" x
  | .ca3706x1 x => auctionConclusionRows "3706.1" x
  | .ca3707 x => auctionConclusionRows "3707" x

abbrev delinquentParcelBiddingRule := readPlan delinquentParcelBiddingPlan
theorem delinquentParcelBidding_cases (key : String) (x : DelinquentParcelBiddingQuestion) (v : Judgments RegionalEffect) :
    resolve (delinquentParcelBiddingRule key) x = some v ↔ permits (delinquentParcelBiddingRule key) x v :=
  prescribed_effect _ _ _

inductive CountyAgreementSafeguardsQuestion where
  | ca3695 (facts : TaxAgencyObjection)
  | ca3695x4 (facts : TaxAgencyObjection)
  | ca3695x5 (facts : TaxAgencyObjection)
  | ca3791x4 (facts : TaxAgencyObjection)
  | ca3795x5 (facts : TaxAgencyObjection)
  | ca3794x3 (facts : TaxAgreementHearing)
  | ca3791x5 (facts : AgencyAgreement)
  | ca3793 (facts : AgencyAgreement)
  | ca3797 (facts : AgencyAgreement)
  | ca3804 (facts : AgencyAgreement)
  deriving Repr, ToJson, FromJson

def countyAgreementSafeguardsPlan : CountyAgreementSafeguardsQuestion → Plan RegionalEffect
  | .ca3695 x => proposalOfDistrictRows "3695" x
  | .ca3695x4 x => proposalOfDistrictRows "3695.4" x
  | .ca3695x5 x => proposalOfDistrictRows "3695.5" x
  | .ca3791x4 x => proposalOfDistrictRows "3791.4" x
  | .ca3795x5 x => proposalOfDistrictRows "3795.5" x
  | .ca3794x3 x => saleHearingRows "3794.3" x
  | .ca3791x5 x => agreementDeliveryRows "3791.5" x
  | .ca3793 x => agreementDeliveryRows "3793" x
  | .ca3797 x => agreementDeliveryRows "3797" x
  | .ca3804 x => agreementDeliveryRows "3804" x

abbrev countyAgreementSafeguardsRule := readPlan countyAgreementSafeguardsPlan
theorem countyAgreementSafeguards_cases (key : String) (x : CountyAgreementSafeguardsQuestion) (v : Judgments RegionalEffect) :
    resolve (countyAgreementSafeguardsRule key) x = some v ↔ permits (countyAgreementSafeguardsRule key) x v :=
  prescribed_effect _ _ _

inductive TitleAndAgencyReportsQuestion where
  | ca3712 (facts : RecordedEncumbrance)
  | ca3710 (facts : DeedReport)
  | ca3716 (facts : DeedReport)
  | ca3718 (facts : DeedReport)
  | ca3720 (facts : DeedReport)
  | ca3724 (facts : DeedReport)
  | ca3805 (facts : DeedReport)
  | ca3811 (facts : DeedReport)
  deriving Repr, ToJson, FromJson

def titleAndAgencyReportsPlan : TitleAndAgencyReportsQuestion → Plan RegionalEffect
  | .ca3712 x => burdenRows "3712" x
  | .ca3710 x => deedReportRows "3710" x
  | .ca3716 x => deedReportRows "3716" x
  | .ca3718 x => deedReportRows "3718" x
  | .ca3720 x => deedReportRows "3720" x
  | .ca3724 x => deedReportRows "3724" x
  | .ca3805 x => deedReportRows "3805" x
  | .ca3811 x => deedReportRows "3811" x

abbrev titleAndAgencyReportsRule := readPlan titleAndAgencyReportsPlan
theorem titleAndAgencyReports_cases (key : String) (x : TitleAndAgencyReportsQuestion) (v : Judgments RegionalEffect) :
    resolve (titleAndAgencyReportsRule key) x = some v ↔ permits (titleAndAgencyReportsRule key) x v :=
  prescribed_effect _ _ _

inductive RescindingParcelSaleQuestion where
  | ca3725 (facts : SaleChallenge)
  | ca3809 (facts : SaleChallenge)
  | ca3728 (facts : TaxDeedOrder)
  | ca3729 (facts : TaxDeedOrder)
  | ca3728x1 (facts : TaxDeedOrder)
  | ca3731 (facts : BoardRescission)
  | ca3731x1 (facts : BoardDesignee)
  deriving Repr, ToJson, FromJson

def rescindingParcelSalePlan : RescindingParcelSaleQuestion → Plan RegionalEffect
  | .ca3725 x => deedChallengeRows "3725" x
  | .ca3809 x => deedChallengeRows "3809" x
  | .ca3728 x => deedPaymentRows "3728" x
  | .ca3729 x => deedPaymentRows "3729" x
  | .ca3728x1 x => deedPaymentRows "3728.1" x
  | .ca3731 x => rescissionRows "3731" x
  | .ca3731x1 x => boardDelegationRows "3731.1" x

abbrev rescindingParcelSaleRule := readPlan rescindingParcelSalePlan
theorem rescindingParcelSale_cases (key : String) (x : RescindingParcelSaleQuestion) (v : Judgments RegionalEffect) :
    resolve (rescindingParcelSaleRule key) x = some v ↔ permits (rescindingParcelSaleRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw

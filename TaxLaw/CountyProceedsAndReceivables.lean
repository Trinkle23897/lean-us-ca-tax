import TaxLaw.AdvancingCountyLevies
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OfferingTaxCertificatesQuestion where
  | ca4505 (facts : LocalCertificateSale)
  | ca4511 (facts : LocalCertificateSale)
  | ca4523 (facts : LocalCertificateSale)
  | ca4528 (facts : LocalCertificateSale)
  | ca4524 (facts : CertificatePayments)
  | ca4531 (facts : CertificatePayments)
  | ca4527 (facts : CertificateRedress)
  deriving Repr, ToJson, FromJson

def offeringTaxCertificatesPlan : OfferingTaxCertificatesQuestion → Plan RegionalEffect
  | .ca4505 x => certificateSaleRows "4505" x
  | .ca4511 x => certificateSaleRows "4511" x
  | .ca4523 x => certificateSaleRows "4523" x
  | .ca4528 x => certificateSaleRows "4528" x
  | .ca4524 x => certificatePaidRows "4524" x
  | .ca4531 x => certificatePaidRows "4531" x
  | .ca4527 x => certificateRefundRows "4527" x

abbrev offeringTaxCertificatesRule := readPlan offeringTaxCertificatesPlan
theorem offeringTaxCertificates_cases (key : String) (x : OfferingTaxCertificatesQuestion) (v : Judgments RegionalEffect) :
    resolve (offeringTaxCertificatesRule key) x = some v ↔ permits (offeringTaxCertificatesRule key) x v :=
  prescribed_effect _ _ _

inductive TaxSaleTrustQuestion where
  | ca4651 (facts : RollRevenue)
  | ca4653x7 (facts : RollRevenue)
  | ca4656x4 (facts : RollRevenue)
  | ca4672x1 (facts : ParcelProceeds)
  | ca4672 (facts : ParcelProceeds)
  | ca4672x3 (facts : ParcelProceeds)
  | ca4673x1 (facts : ParcelProceeds)
  | ca4675x1 (facts : CountyClaimOfficer)
  | ca4675 (facts : SaleBalanceClaim)
  | ca4676 (facts : SurplusNotice)
  deriving Repr, ToJson, FromJson

def taxSaleTrustPlan : TaxSaleTrustQuestion → Plan RegionalEffect
  | .ca4651 x => rollRevenueRows "4651" x
  | .ca4653x7 x => rollRevenueRows "4653.7" x
  | .ca4656x4 x => rollRevenueRows "4656.4" x
  | .ca4672x1 x => parcelFundRows "4672.1" x
  | .ca4672 x => parcelFundRows "4672" x
  | .ca4672x3 x => parcelFundRows "4672.3" x
  | .ca4673x1 x => parcelFundRows "4673.1" x
  | .ca4675x1 x => claimOfficerRows "4675.1" x
  | .ca4675 x => saleBalanceRows "4675" x
  | .ca4676 x => surplusNoticeRows "4676" x

abbrev taxSaleTrustRule := readPlan taxSaleTrustPlan
theorem taxSaleTrust_cases (key : String) (x : TaxSaleTrustQuestion) (v : Judgments RegionalEffect) :
    resolve (taxSaleTrustRule key) x = some v ↔ permits (taxSaleTrustRule key) x v :=
  prescribed_effect _ _ _

inductive AdvancingCountyTaxesQuestion where
  | ca4701 (facts : AdvanceElection)
  | ca4702 (facts : AdvanceElection)
  | ca4702x5 (facts : AdvanceElection)
  | ca4703 (facts : AdvanceElection)
  | ca4703x2 (facts : AdvanceElection)
  | ca4705 (facts : AdvancedLevy)
  | ca4709 (facts : AdvancedLevy)
  | ca4708 (facts : ReceivedLevy)
  | ca4710 (facts : ReceivedLevy)
  | ca4711 (facts : ReceivedLevy)
  | ca4717 (facts : CountyDeficiency)
  deriving Repr, ToJson, FromJson

def advancingCountyTaxesPlan : AdvancingCountyTaxesQuestion → Plan RegionalEffect
  | .ca4701 x => advanceElectionRows "4701" x
  | .ca4702 x => advanceElectionRows "4702" x
  | .ca4702x5 x => advanceElectionRows "4702.5" x
  | .ca4703 x => advanceElectionRows "4703" x
  | .ca4703x2 x => advanceElectionRows "4703.2" x
  | .ca4705 x => advancedLevyRows "4705" x
  | .ca4709 x => advancedLevyRows "4709" x
  | .ca4708 x => receivedLevyRows "4708" x
  | .ca4710 x => receivedLevyRows "4710" x
  | .ca4711 x => receivedLevyRows "4711" x
  | .ca4717 x => deficiencyRows "4717" x

abbrev advancingCountyTaxesRule := readPlan advancingCountyTaxesPlan
theorem advancingCountyTaxes_cases (key : String) (x : AdvancingCountyTaxesQuestion) (v : Judgments RegionalEffect) :
    resolve (advancingCountyTaxesRule key) x = some v ↔ permits (advancingCountyTaxesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw

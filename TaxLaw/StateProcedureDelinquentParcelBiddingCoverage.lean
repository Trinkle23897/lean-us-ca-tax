import TaxLaw.StateProcedureDelinquentParcelBiddingRules
namespace TaxLaw.StateProcedureDelinquentParcelBiddingLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def delinquentParcelBiddingCode : DelinquentParcelBiddingQuestion → Code
  | .ca3692 .. => .ca3692
  | .ca3692x1 .. => .ca3692x1
  | .ca3692x2 .. => .ca3692x2
  | .ca3692x3 .. => .ca3692x3
  | .ca3693v20224515 .. => .ca3693v20224515
  | .ca3693v20224516 .. => .ca3693v20224516
  | .ca3698 .. => .ca3698
  | .ca3698x5 .. => .ca3698x5
  | .ca3793x1 .. => .ca3793x1
  | .ca3698x7 .. => .ca3698x7
  | .ca3706 .. => .ca3706
  | .ca3706x1 .. => .ca3706x1
  | .ca3707 .. => .ca3707

theorem delinquentParcelBidding_every_paragraph (x : DelinquentParcelBiddingQuestion) :
    coveredRows (delinquentParcelBiddingPlan x) (delinquentParcelBiddingCode x).words ∧
    consequence ⟨delinquentParcelBiddingCode x,some true,.delinquentParcelBidding x⟩ = .effect (.delinquentParcelBidding (decidePlan (delinquentParcelBiddingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyAgreementSafeguardsCode : CountyAgreementSafeguardsQuestion → Code
  | .ca3695 .. => .ca3695
  | .ca3695x4 .. => .ca3695x4
  | .ca3695x5 .. => .ca3695x5
  | .ca3791x4 .. => .ca3791x4
  | .ca3795x5 .. => .ca3795x5
  | .ca3794x3 .. => .ca3794x3
  | .ca3791x5 .. => .ca3791x5
  | .ca3793 .. => .ca3793
  | .ca3797 .. => .ca3797
  | .ca3804 .. => .ca3804

theorem countyAgreementSafeguards_every_paragraph (x : CountyAgreementSafeguardsQuestion) :
    coveredRows (countyAgreementSafeguardsPlan x) (countyAgreementSafeguardsCode x).words ∧
    consequence ⟨countyAgreementSafeguardsCode x,some true,.countyAgreementSafeguards x⟩ = .effect (.countyAgreementSafeguards (decidePlan (countyAgreementSafeguardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def titleAndAgencyReportsCode : TitleAndAgencyReportsQuestion → Code
  | .ca3712 .. => .ca3712
  | .ca3710 .. => .ca3710
  | .ca3716 .. => .ca3716
  | .ca3718 .. => .ca3718
  | .ca3720 .. => .ca3720
  | .ca3724 .. => .ca3724
  | .ca3805 .. => .ca3805
  | .ca3811 .. => .ca3811

theorem titleAndAgencyReports_every_paragraph (x : TitleAndAgencyReportsQuestion) :
    coveredRows (titleAndAgencyReportsPlan x) (titleAndAgencyReportsCode x).words ∧
    consequence ⟨titleAndAgencyReportsCode x,some true,.titleAndAgencyReports x⟩ = .effect (.titleAndAgencyReports (decidePlan (titleAndAgencyReportsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def rescindingParcelSaleCode : RescindingParcelSaleQuestion → Code
  | .ca3725 .. => .ca3725
  | .ca3809 .. => .ca3809
  | .ca3728 .. => .ca3728
  | .ca3729 .. => .ca3729
  | .ca3728x1 .. => .ca3728x1
  | .ca3731 .. => .ca3731
  | .ca3731x1 .. => .ca3731x1

theorem rescindingParcelSale_every_paragraph (x : RescindingParcelSaleQuestion) :
    coveredRows (rescindingParcelSalePlan x) (rescindingParcelSaleCode x).words ∧
    consequence ⟨rescindingParcelSaleCode x,some true,.rescindingParcelSale x⟩ = .effect (.rescindingParcelSale (decidePlan (rescindingParcelSalePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def offeringTaxCertificatesCode : OfferingTaxCertificatesQuestion → Code
  | .ca4505 .. => .ca4505
  | .ca4511 .. => .ca4511
  | .ca4523 .. => .ca4523
  | .ca4528 .. => .ca4528
  | .ca4524 .. => .ca4524
  | .ca4531 .. => .ca4531
  | .ca4527 .. => .ca4527

theorem offeringTaxCertificates_every_paragraph (x : OfferingTaxCertificatesQuestion) :
    coveredRows (offeringTaxCertificatesPlan x) (offeringTaxCertificatesCode x).words ∧
    consequence ⟨offeringTaxCertificatesCode x,some true,.offeringTaxCertificates x⟩ = .effect (.offeringTaxCertificates (decidePlan (offeringTaxCertificatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxSaleTrustCode : TaxSaleTrustQuestion → Code
  | .ca4651 .. => .ca4651
  | .ca4653x7 .. => .ca4653x7
  | .ca4656x4 .. => .ca4656x4
  | .ca4672x1 .. => .ca4672x1
  | .ca4672 .. => .ca4672
  | .ca4672x3 .. => .ca4672x3
  | .ca4673x1 .. => .ca4673x1
  | .ca4675x1 .. => .ca4675x1
  | .ca4675 .. => .ca4675
  | .ca4676 .. => .ca4676

theorem taxSaleTrust_every_paragraph (x : TaxSaleTrustQuestion) :
    coveredRows (taxSaleTrustPlan x) (taxSaleTrustCode x).words ∧
    consequence ⟨taxSaleTrustCode x,some true,.taxSaleTrust x⟩ = .effect (.taxSaleTrust (decidePlan (taxSaleTrustPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def advancingCountyTaxesCode : AdvancingCountyTaxesQuestion → Code
  | .ca4701 .. => .ca4701
  | .ca4702 .. => .ca4702
  | .ca4702x5 .. => .ca4702x5
  | .ca4703 .. => .ca4703
  | .ca4703x2 .. => .ca4703x2
  | .ca4705 .. => .ca4705
  | .ca4709 .. => .ca4709
  | .ca4708 .. => .ca4708
  | .ca4710 .. => .ca4710
  | .ca4711 .. => .ca4711
  | .ca4717 .. => .ca4717

theorem advancingCountyTaxes_every_paragraph (x : AdvancingCountyTaxesQuestion) :
    coveredRows (advancingCountyTaxesPlan x) (advancingCountyTaxesCode x).words ∧
    consequence ⟨advancingCountyTaxesCode x,some true,.advancingCountyTaxes x⟩ = .effect (.advancingCountyTaxes (decidePlan (advancingCountyTaxesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localRollChangesCode : LocalRollChangesQuestion → Code
  | .ca4804 .. => .ca4804
  | .ca4806 .. => .ca4806
  | .ca4808 .. => .ca4808
  | .ca4831 .. => .ca4831
  | .ca4836 .. => .ca4836
  | .ca4836x5 .. => .ca4836x5
  | .ca4838 .. => .ca4838
  | .ca4840 .. => .ca4840
  | .ca4842 .. => .ca4842
  | .ca4833x1 .. => .ca4833x1
  | .ca4985x3 .. => .ca4985x3
  | .ca4985x5 .. => .ca4985x5
  | .ca4837x5 .. => .ca4837x5

theorem localRollChanges_every_paragraph (x : LocalRollChangesQuestion) :
    coveredRows (localRollChangesPlan x) (localRollChangesCode x).words ∧
    consequence ⟨localRollChangesCode x,some true,.localRollChanges x⟩ = .effect (.localRollChanges (decidePlan (localRollChangesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def wrongParcelRecoveryCode : WrongParcelRecoveryQuestion → Code
  | .ca4911 .. => .ca4911
  | .ca4911x1 .. => .ca4911x1
  | .ca4913 .. => .ca4913
  | .ca4920 .. => .ca4920
  | .ca4922 .. => .ca4922
  | .ca4947 .. => .ca4947
  | .ca4948 .. => .ca4948

theorem wrongParcelRecovery_every_paragraph (x : WrongParcelRecoveryQuestion) :
    coveredRows (wrongParcelRecoveryPlan x) (wrongParcelRecoveryCode x).words ∧
    consequence ⟨wrongParcelRecoveryCode x,some true,.wrongParcelRecovery x⟩ = .effect (.wrongParcelRecovery (decidePlan (wrongParcelRecoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localChargeReliefCode : LocalChargeReliefQuestion → Code
  | .ca4985x05 .. => .ca4985x05
  | .ca4985x1 .. => .ca4985x1
  | .ca4985 .. => .ca4985
  | .ca4985x2 .. => .ca4985x2
  | .ca4986 .. => .ca4986
  | .ca4986x8 .. => .ca4986x8
  | .ca5011 .. => .ca5011

theorem localChargeRelief_every_paragraph (x : LocalChargeReliefQuestion) :
    coveredRows (localChargeReliefPlan x) (localChargeReliefCode x).words ∧
    consequence ⟨localChargeReliefCode x,some true,.localChargeRelief x⟩ = .effect (.localChargeRelief (decidePlan (localChargeReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def escheatAndPublicLandCode : EscheatAndPublicLandQuestion → Code
  | .ca4986x5 .. => .ca4986x5
  | .ca4986x6 .. => .ca4986x6
  | .ca4991 .. => .ca4991
  | .ca4992 .. => .ca4992
  | .ca5029 .. => .ca5029
  | .ca5061 .. => .ca5061
  | .ca5062 .. => .ca5062
  | .ca5063 .. => .ca5063

theorem escheatAndPublicLand_every_paragraph (x : EscheatAndPublicLandQuestion) :
    coveredRows (escheatAndPublicLandPlan x) (escheatAndPublicLandCode x).words ∧
    consequence ⟨escheatAndPublicLandCode x,some true,.escheatAndPublicLand x⟩ = .effect (.escheatAndPublicLand (decidePlan (escheatAndPublicLandPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicParcelTransfersCode : PublicParcelTransfersQuestion → Code
  | .ca5081 .. => .ca5081
  | .ca5082x1 .. => .ca5082x1
  | .ca5082 .. => .ca5082
  | .ca5084 .. => .ca5084
  | .ca5086 .. => .ca5086
  | .ca5086x2 .. => .ca5086x2
  | .ca5090 .. => .ca5090
  | .ca5091 .. => .ca5091
  | .ca5096x7 .. => .ca5096x7

theorem publicParcelTransfers_every_paragraph (x : PublicParcelTransfersQuestion) :
    coveredRows (publicParcelTransfersPlan x) (publicParcelTransfersCode x).words ∧
    consequence ⟨publicParcelTransfersCode x,some true,.publicParcelTransfers x⟩ = .effect (.publicParcelTransfers (decidePlan (publicParcelTransfersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundAfterReassessmentCode : RefundAfterReassessmentQuestion → Code
  | .ca5096x1 .. => .ca5096x1
  | .ca5096 .. => .ca5096
  | .ca5097x02 .. => .ca5097x02
  | .ca5097x2 .. => .ca5097x2
  | .ca5097 .. => .ca5097
  | .ca5104 .. => .ca5104
  | .ca5105 .. => .ca5105
  | .ca5109 .. => .ca5109
  | .ca5096x8 .. => .ca5096x8

theorem refundAfterReassessment_every_paragraph (x : RefundAfterReassessmentQuestion) :
    coveredRows (refundAfterReassessmentPlan x) (refundAfterReassessmentCode x).words ∧
    consequence ⟨refundAfterReassessmentCode x,some true,.refundAfterReassessment x⟩ = .effect (.refundAfterReassessment (decidePlan (refundAfterReassessmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca3692 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3692 (countyBidProcess false))
  | .ca3692x1 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3692x1 (countyBidProcess false))
  | .ca3692x2 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3692x2 (countyBidProcess false))
  | .ca3692x3 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3692x3 (countyBidProcess false))
  | .ca3693v20224515 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3693v20224515 (countyBidProcess false))
  | .ca3693v20224516 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3693v20224516 (countyBidProcess true))
  | .ca3698 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3698 (bidAtSecondSale false))
  | .ca3698x5 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3698x5 (bidAtSecondSale false))
  | .ca3793x1 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3793x1 (bidAtSecondSale false))
  | .ca3698x7 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3698x7 (bidAtSecondSale true))
  | .ca3706 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3706 highestCountyOffer)
  | .ca3706x1 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3706x1 highestCountyOffer)
  | .ca3707 => interpretationOf library delinquentParcelBiddingCode delinquentParcelBiddingPlan
      .delinquentParcelBidding .delinquentParcelBidding delinquentParcelBidding_every_paragraph (.ca3707 highestCountyOffer)
  | .ca3695 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3695 (agencyApplication true))
  | .ca3695x4 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3695x4 (agencyApplication true))
  | .ca3695x5 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3695x5 (agencyApplication false))
  | .ca3791x4 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3791x4 (agencyApplication false))
  | .ca3795x5 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3795x5 (agencyApplication false))
  | .ca3794x3 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3794x3 agencyHearing)
  | .ca3791x5 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3791x5 executedParcelDeal)
  | .ca3793 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3793 executedParcelDeal)
  | .ca3797 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3797 executedParcelDeal)
  | .ca3804 => interpretationOf library countyAgreementSafeguardsCode countyAgreementSafeguardsPlan
      .countyAgreementSafeguards .countyAgreementSafeguards countyAgreementSafeguards_every_paragraph (.ca3804 executedParcelDeal)
  | .ca3712 => interpretationOf library titleAndAgencyReportsCode titleAndAgencyReportsPlan
      .titleAndAgencyReports .titleAndAgencyReports titleAndAgencyReports_every_paragraph (.ca3712 ⟨.improvementBond true true,850000,800000,70000⟩)
  | .ca3710 => interpretationOf library titleAndAgencyReportsCode titleAndAgencyReportsPlan
      .titleAndAgencyReports .titleAndAgencyReports titleAndAgencyReports_every_paragraph (.ca3710 deedWithClaim)
  | .ca3716 => interpretationOf library titleAndAgencyReportsCode titleAndAgencyReportsPlan
      .titleAndAgencyReports .titleAndAgencyReports titleAndAgencyReports_every_paragraph (.ca3716 deedWithClaim)
  | .ca3718 => interpretationOf library titleAndAgencyReportsCode titleAndAgencyReportsPlan
      .titleAndAgencyReports .titleAndAgencyReports titleAndAgencyReports_every_paragraph (.ca3718 deedWithClaim)
  | .ca3720 => interpretationOf library titleAndAgencyReportsCode titleAndAgencyReportsPlan
      .titleAndAgencyReports .titleAndAgencyReports titleAndAgencyReports_every_paragraph (.ca3720 deedWithClaim)
  | .ca3724 => interpretationOf library titleAndAgencyReportsCode titleAndAgencyReportsPlan
      .titleAndAgencyReports .titleAndAgencyReports titleAndAgencyReports_every_paragraph (.ca3724 deedWithClaim)
  | .ca3805 => interpretationOf library titleAndAgencyReportsCode titleAndAgencyReportsPlan
      .titleAndAgencyReports .titleAndAgencyReports titleAndAgencyReports_every_paragraph (.ca3805 deedWithClaim)
  | .ca3811 => interpretationOf library titleAndAgencyReportsCode titleAndAgencyReportsPlan
      .titleAndAgencyReports .titleAndAgencyReports titleAndAgencyReports_every_paragraph (.ca3811 deedWithClaim)
  | .ca3725 => interpretationOf library rescindingParcelSaleCode rescindingParcelSalePlan
      .rescindingParcelSale .rescindingParcelSale rescindingParcelSale_every_paragraph (.ca3725 postRefusalSuit)
  | .ca3809 => interpretationOf library rescindingParcelSaleCode rescindingParcelSalePlan
      .rescindingParcelSale .rescindingParcelSale rescindingParcelSale_every_paragraph (.ca3809 postRefusalSuit)
  | .ca3728 => interpretationOf library rescindingParcelSaleCode rescindingParcelSalePlan
      .rescindingParcelSale .rescindingParcelSale rescindingParcelSale_every_paragraph (.ca3728 (courtFindsVoid true))
  | .ca3729 => interpretationOf library rescindingParcelSaleCode rescindingParcelSalePlan
      .rescindingParcelSale .rescindingParcelSale rescindingParcelSale_every_paragraph (.ca3729 (courtFindsVoid true))
  | .ca3728x1 => interpretationOf library rescindingParcelSaleCode rescindingParcelSalePlan
      .rescindingParcelSale .rescindingParcelSale rescindingParcelSale_every_paragraph (.ca3728x1 (courtFindsVoid false))
  | .ca3731 => interpretationOf library rescindingParcelSaleCode rescindingParcelSalePlan
      .rescindingParcelSale .rescindingParcelSale rescindingParcelSale_every_paragraph (.ca3731 boardHearsRescission)
  | .ca3731x1 => interpretationOf library rescindingParcelSaleCode rescindingParcelSalePlan
      .rescindingParcelSale .rescindingParcelSale rescindingParcelSale_every_paragraph (.ca3731x1 ⟨true,true,true,true⟩)
  | .ca4505 => interpretationOf library offeringTaxCertificatesCode offeringTaxCertificatesPlan
      .offeringTaxCertificates .offeringTaxCertificates offeringTaxCertificates_every_paragraph (.ca4505 lowValueCertificate)
  | .ca4511 => interpretationOf library offeringTaxCertificatesCode offeringTaxCertificatesPlan
      .offeringTaxCertificates .offeringTaxCertificates offeringTaxCertificates_every_paragraph (.ca4511 lowValueCertificate)
  | .ca4523 => interpretationOf library offeringTaxCertificatesCode offeringTaxCertificatesPlan
      .offeringTaxCertificates .offeringTaxCertificates offeringTaxCertificates_every_paragraph (.ca4523 lowValueCertificate)
  | .ca4528 => interpretationOf library offeringTaxCertificatesCode offeringTaxCertificatesPlan
      .offeringTaxCertificates .offeringTaxCertificates offeringTaxCertificates_every_paragraph (.ca4528 lowValueCertificate)
  | .ca4524 => interpretationOf library offeringTaxCertificatesCode offeringTaxCertificatesPlan
      .offeringTaxCertificates .offeringTaxCertificates offeringTaxCertificates_every_paragraph (.ca4524 ⟨[(3200,60000),(2000,34000)],68500,true,true,true,true,500,500⟩)
  | .ca4531 => interpretationOf library offeringTaxCertificatesCode offeringTaxCertificatesPlan
      .offeringTaxCertificates .offeringTaxCertificates offeringTaxCertificates_every_paragraph (.ca4531 ⟨[(3200,60000),(2000,34000)],68500,true,true,true,true,500,500⟩)
  | .ca4527 => interpretationOf library offeringTaxCertificatesCode offeringTaxCertificatesPlan
      .offeringTaxCertificates .offeringTaxCertificates offeringTaxCertificates_every_paragraph (.ca4527 canceledPenalty)
  | .ca4651 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4651 ⟨false,true,false,false,12000,true,6000,true⟩)
  | .ca4653x7 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4653x7 ⟨false,true,false,false,12000,true,6000,true⟩)
  | .ca4656x4 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4656x4 ⟨false,true,false,false,12000,true,6000,true⟩)
  | .ca4672x1 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4672x1 secondSaleProceeds)
  | .ca4672 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4672 secondSaleProceeds)
  | .ca4672x3 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4672x3 secondSaleProceeds)
  | .ca4673x1 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4673x1 secondSaleProceeds)
  | .ca4675x1 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4675x1 ⟨true,true,true,true,true,true,false⟩)
  | .ca4675 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4675 recordedLienClaim)
  | .ca4676 => interpretationOf library taxSaleTrustCode taxSaleTrustPlan
      .taxSaleTrust .taxSaleTrust taxSaleTrust_every_paragraph (.ca4676 publishedSurplus)
  | .ca4701 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4701 (advanceCounty false))
  | .ca4702 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4702 (advanceCounty false))
  | .ca4702x5 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4702x5 (advanceCounty false))
  | .ca4703 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4703 (advanceCounty false))
  | .ca4703x2 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4703x2 (advanceCounty true))
  | .ca4705 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4705 partiallyAdvancedRoll)
  | .ca4709 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4709 partiallyAdvancedRoll)
  | .ca4708 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4708 receiptCounty)
  | .ca4710 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4710 receiptCounty)
  | .ca4711 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4711 receiptCounty)
  | .ca4717 => interpretationOf library advancingCountyTaxesCode advancingCountyTaxesPlan
      .advancingCountyTaxes .advancingCountyTaxes advancingCountyTaxes_every_paragraph (.ca4717 partialCountyPayment)
  | .ca4804 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4804 ⟨⟨true,true,true,true,true,true,true⟩,false,true,true⟩)
  | .ca4806 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4806 ⟨⟨1938,6,5⟩,false,true,true,true,false⟩)
  | .ca4808 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4808 ⟨⟨2025,1,4⟩,⟨2025,12,10⟩,⟨2026,1,4⟩,true,true,false,true,true,true,false,true⟩)
  | .ca4831 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4831 adjustmentAudit)
  | .ca4836 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4836 adjustmentAudit)
  | .ca4836x5 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4836x5 adjustmentAudit)
  | .ca4838 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4838 adjustmentAudit)
  | .ca4840 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4840 adjustmentAudit)
  | .ca4842 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4842 (⟨2025,4,10⟩,⟨2025,5,1⟩,⟨2025,6,9⟩,7,false))
  | .ca4833x1 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4833x1 (appealEighty false))
  | .ca4985x3 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4985x3 (appealEighty false))
  | .ca4985x5 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4985x5 (appealEighty true))
  | .ca4837x5 => interpretationOf library localRollChangesCode localRollChangesPlan
      .localRollChanges .localRollChanges localRollChanges_every_paragraph (.ca4837x5 earlyEscapeCredit)
  | .ca4911 => interpretationOf library wrongParcelRecoveryCode wrongParcelRecoveryPlan
      .wrongParcelRecovery .wrongParcelRecovery wrongParcelRecovery_every_paragraph (.ca4911 (wrongParcelCredit (.tax false false false) false))
  | .ca4911x1 => interpretationOf library wrongParcelRecoveryCode wrongParcelRecoveryPlan
      .wrongParcelRecovery .wrongParcelRecovery wrongParcelRecovery_every_paragraph (.ca4911x1 (wrongParcelCredit (.tax true false false) true))
  | .ca4913 => interpretationOf library wrongParcelRecoveryCode wrongParcelRecoveryPlan
      .wrongParcelRecovery .wrongParcelRecovery wrongParcelRecovery_every_paragraph (.ca4913 (wrongParcelCredit (.tax true false false) true))
  | .ca4920 => interpretationOf library wrongParcelRecoveryCode wrongParcelRecoveryPlan
      .wrongParcelRecovery .wrongParcelRecovery wrongParcelRecovery_every_paragraph (.ca4920 (wrongParcelCredit (.redemption false true true) true))
  | .ca4922 => interpretationOf library wrongParcelRecoveryCode wrongParcelRecoveryPlan
      .wrongParcelRecovery .wrongParcelRecovery wrongParcelRecovery_every_paragraph (.ca4922 (wrongParcelCredit (.redemption false true true) true))
  | .ca4947 => interpretationOf library wrongParcelRecoveryCode wrongParcelRecoveryPlan
      .wrongParcelRecovery .wrongParcelRecovery wrongParcelRecovery_every_paragraph (.ca4947 ⟨⟨2025,6,5⟩,some ⟨2025,6,15⟩,true,true,8000000,11000,true,some 10500⟩)
  | .ca4948 => interpretationOf library wrongParcelRecoveryCode wrongParcelRecoveryPlan
      .wrongParcelRecovery .wrongParcelRecovery wrongParcelRecovery_every_paragraph (.ca4948 ⟨⟨2025,6,5⟩,some ⟨2025,6,15⟩,true,true,8000000,11000,true,some 10500⟩)
  | .ca4985x05 => interpretationOf library localChargeReliefCode localChargeReliefPlan
      .localChargeRelief .localChargeRelief localChargeRelief_every_paragraph (.ca4985x05 housingStay)
  | .ca4985x1 => interpretationOf library localChargeReliefCode localChargeReliefPlan
      .localChargeRelief .localChargeRelief localChargeRelief_every_paragraph (.ca4985x1 erroneousCharge)
  | .ca4985 => interpretationOf library localChargeReliefCode localChargeReliefPlan
      .localChargeRelief .localChargeRelief localChargeRelief_every_paragraph (.ca4985 erroneousCharge)
  | .ca4985x2 => interpretationOf library localChargeReliefCode localChargeReliefPlan
      .localChargeRelief .localChargeRelief localChargeRelief_every_paragraph (.ca4985x2 countyHardship)
  | .ca4986 => interpretationOf library localChargeReliefCode localChargeReliefPlan
      .localChargeRelief .localChargeRelief localChargeRelief_every_paragraph (.ca4986 lateCollectedLevy)
  | .ca4986x8 => interpretationOf library localChargeReliefCode localChargeReliefPlan
      .localChargeRelief .localChargeRelief localChargeRelief_every_paragraph (.ca4986x8 lateCollectedLevy)
  | .ca5011 => interpretationOf library localChargeReliefCode localChargeReliefPlan
      .localChargeRelief .localChargeRelief localChargeRelief_every_paragraph (.ca5011 lateCollectedLevy)
  | .ca4986x5 => interpretationOf library escheatAndPublicLandCode escheatAndPublicLandPlan
      .escheatAndPublicLand .escheatAndPublicLand escheatAndPublicLand_every_paragraph (.ca4986x5 (missingHeir true))
  | .ca4986x6 => interpretationOf library escheatAndPublicLandCode escheatAndPublicLandPlan
      .escheatAndPublicLand .escheatAndPublicLand escheatAndPublicLand_every_paragraph (.ca4986x6 (missingHeir false))
  | .ca4991 => interpretationOf library escheatAndPublicLandCode escheatAndPublicLandPlan
      .escheatAndPublicLand .escheatAndPublicLand escheatAndPublicLand_every_paragraph (.ca4991 ⟨some ⟨2025,7,1⟩,some ⟨2025,6,30⟩,false,false,true,true,false,true,false,true⟩)
  | .ca4992 => interpretationOf library escheatAndPublicLandCode escheatAndPublicLandPlan
      .escheatAndPublicLand .escheatAndPublicLand escheatAndPublicLand_every_paragraph (.ca4992 ⟨some ⟨2025,7,1⟩,some ⟨2025,6,30⟩,false,false,true,true,false,true,false,true⟩)
  | .ca5029 => interpretationOf library escheatAndPublicLandCode escheatAndPublicLandPlan
      .escheatAndPublicLand .escheatAndPublicLand escheatAndPublicLand_every_paragraph (.ca5029 ⟨false,false,false,true,false,true,true,true,false,false,false⟩)
  | .ca5061 => interpretationOf library escheatAndPublicLandCode escheatAndPublicLandPlan
      .escheatAndPublicLand .escheatAndPublicLand escheatAndPublicLand_every_paragraph (.ca5061 ⟨false,false,false,true,false,true,true,true,false,false,false⟩)
  | .ca5062 => interpretationOf library escheatAndPublicLandCode escheatAndPublicLandPlan
      .escheatAndPublicLand .escheatAndPublicLand escheatAndPublicLand_every_paragraph (.ca5062 ⟨false,false,false,true,false,true,true,true,false,false,false⟩)
  | .ca5063 => interpretationOf library escheatAndPublicLandCode escheatAndPublicLandPlan
      .escheatAndPublicLand .escheatAndPublicLand escheatAndPublicLand_every_paragraph (.ca5063 ⟨false,false,false,true,false,true,true,true,false,false,false⟩)
  | .ca5081 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5081 negotiatedTaking)
  | .ca5082x1 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5082x1 negotiatedTaking)
  | .ca5082 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5082 negotiatedTaking)
  | .ca5084 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5084 negotiatedTaking)
  | .ca5086 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5086 negotiatedTaking)
  | .ca5086x2 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5086x2 negotiatedTaking)
  | .ca5090 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5090 negotiatedTaking)
  | .ca5091 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5091 negotiatedTaking)
  | .ca5096x7 => interpretationOf library publicParcelTransfersCode publicParcelTransfersPlan
      .publicParcelTransfers .publicParcelTransfers publicParcelTransfers_every_paragraph (.ca5096x7 negotiatedTaking)
  | .ca5096x1 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5096x1 unadvisedRefund)
  | .ca5096 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5096 unadvisedRefund)
  | .ca5097x02 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5097x02 unadvisedRefund)
  | .ca5097x2 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5097x2 unadvisedRefund)
  | .ca5097 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5097 unadvisedRefund)
  | .ca5104 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5104 unadvisedRefund)
  | .ca5105 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5105 unadvisedRefund)
  | .ca5109 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5109 {unadvisedRefund with parcel := {wronglyUndetached with exemptionPrincipalSection := 218, solelyDueToEligibleAssesseeOrOccupant := true}})
  | .ca5096x8 => interpretationOf library refundAfterReassessmentCode refundAfterReassessmentPlan
      .refundAfterReassessment .refundAfterReassessment refundAfterReassessment_every_paragraph (.ca5096x8 ⟨true,true,some ⟨2025,3,14⟩,true,120000,25000,24000⟩)

def catalog : List Code := [
  .ca3692, .ca3692x1, .ca3692x2, .ca3692x3, .ca3693v20224515,
  .ca3693v20224516, .ca3698, .ca3698x5, .ca3793x1, .ca3698x7,
  .ca3706, .ca3706x1, .ca3707, .ca3695, .ca3695x4,
  .ca3695x5, .ca3791x4, .ca3795x5, .ca3794x3, .ca3791x5,
  .ca3793, .ca3797, .ca3804, .ca3712, .ca3710,
  .ca3716, .ca3718, .ca3720, .ca3724, .ca3805,
  .ca3811, .ca3725, .ca3809, .ca3728, .ca3729,
  .ca3728x1, .ca3731, .ca3731x1, .ca4505, .ca4511,
  .ca4523, .ca4528, .ca4524, .ca4531, .ca4527,
  .ca4651, .ca4653x7, .ca4656x4, .ca4672x1, .ca4672,
  .ca4672x3, .ca4673x1, .ca4675x1, .ca4675, .ca4676,
  .ca4701, .ca4702, .ca4702x5, .ca4703, .ca4703x2,
  .ca4705, .ca4709, .ca4708, .ca4710, .ca4711,
  .ca4717, .ca4804, .ca4806, .ca4808, .ca4831,
  .ca4836, .ca4836x5, .ca4838, .ca4840, .ca4842,
  .ca4833x1, .ca4985x3, .ca4985x5, .ca4837x5, .ca4911,
  .ca4911x1, .ca4913, .ca4920, .ca4922, .ca4947,
  .ca4948, .ca4985x05, .ca4985x1, .ca4985, .ca4985x2,
  .ca4986, .ca4986x8, .ca5011, .ca4986x5, .ca4986x6,
  .ca4991, .ca4992, .ca5029, .ca5061, .ca5062,
  .ca5063, .ca5081, .ca5082x1, .ca5082, .ca5084,
  .ca5086, .ca5086x2, .ca5090, .ca5091, .ca5096x7,
  .ca5096x1, .ca5096, .ca5097x02, .ca5097x2, .ca5097,
  .ca5104, .ca5105, .ca5109, .ca5096x8]
end TaxLaw.StateProcedureDelinquentParcelBiddingLaw

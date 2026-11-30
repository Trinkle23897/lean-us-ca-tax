import TaxLaw.BusinessCreditsExciseDistributorRules
namespace TaxLaw.BusinessCreditsExciseDistributorLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def exciseDistributorCode : ExciseDistributorQuestion → Code
  | .distributorTax30008 .. => .distributorTax30008
  | .distributorTax30011 .. => .distributorTax30011
  | .distributorTax30014 .. => .distributorTax30014
  | .distributorTax30016 .. => .distributorTax30016
  | .distributorTax30018 .. => .distributorTax30018
  | .distributorTax30102 .. => .distributorTax30102
  | .distributorTax30108 .. => .distributorTax30108
  | .distributorTax30111 .. => .distributorTax30111
  | .distributorTax30121 .. => .distributorTax30121
  | .distributorTax30123 .. => .distributorTax30123
  | .distributorTax30182 .. => .distributorTax30182
  | .distributorTax30183 .. => .distributorTax30183
  | .distributorTax30211 .. => .distributorTax30211
  | .distributorTax30005_5 .. => .distributorTax30005_5
  | .distributorTax30103_5 .. => .distributorTax30103_5
  | .distributorTax30130_50 .. => .distributorTax30130_50
  | .distributorTax30130_51 .. => .distributorTax30130_51
  | .distributorTax30130_52 .. => .distributorTax30130_52
  | .distributorTax30131_1 .. => .distributorTax30131_1
  | .distributorTax30131_2 .. => .distributorTax30131_2
  | .distributorTax30176_1 .. => .distributorTax30176_1

theorem exciseDistributor_every_paragraph (x : ExciseDistributorQuestion) :
    coveredRows (exciseDistributorPlan x) (exciseDistributorCode x).words ∧
    consequence ⟨exciseDistributorCode x,some true,.exciseDistributor x⟩ = .effect (.exciseDistributor (decidePlan (exciseDistributorPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def vaporRetailCode : VaporRetailQuestion → Code
  | .vaporSale31001 .. => .vaporSale31001
  | .vaporSale31002 .. => .vaporSale31002
  | .vaporSale31004 .. => .vaporSale31004
  | .vaporSale31005 .. => .vaporSale31005
  | .vaporSale31008 .. => .vaporSale31008

theorem vaporRetail_every_paragraph (x : VaporRetailQuestion) :
    coveredRows (vaporRetailPlan x) (vaporRetailCode x).words ∧
    consequence ⟨vaporRetailCode x,some true,.vaporRetail x⟩ = .effect (.vaporRetail (decidePlan (vaporRetailPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def smokeAllocationsCode : SmokeAllocationsQuestion → Code
  | .tobaccoFund30122 .. => .tobaccoFund30122
  | .tobaccoFund30124 .. => .tobaccoFund30124
  | .tobaccoFund30461 .. => .tobaccoFund30461
  | .tobaccoFund30462 .. => .tobaccoFund30462
  | .tobaccoFund30130_53 .. => .tobaccoFund30130_53
  | .tobaccoFund30130_54 .. => .tobaccoFund30130_54
  | .tobaccoFund30130_55 .. => .tobaccoFund30130_55
  | .tobaccoFund30130_56 .. => .tobaccoFund30130_56
  | .tobaccoFund30130_57 .. => .tobaccoFund30130_57
  | .tobaccoFund30130_58 .. => .tobaccoFund30130_58
  | .tobaccoFund30131_4 .. => .tobaccoFund30131_4
  | .tobaccoFund30461_6 .. => .tobaccoFund30461_6
  | .tobaccoFund30462_1 .. => .tobaccoFund30462_1

theorem smokeAllocations_every_paragraph (x : SmokeAllocationsQuestion) :
    coveredRows (smokeAllocationsPlan x) (smokeAllocationsCode x).words ∧
    consequence ⟨smokeAllocationsCode x,some true,.smokeAllocations x⟩ = .effect (.smokeAllocations (decidePlan (smokeAllocationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stampLicensingCode : StampLicensingQuestion → Code
  | .stampsInspection30162 .. => .stampsInspection30162
  | .stampsInspection30163 .. => .stampsInspection30163
  | .stampsInspection30168 .. => .stampsInspection30168
  | .stampsInspection30435 .. => .stampsInspection30435
  | .stampsInspection30436 .. => .stampsInspection30436
  | .stampsInspection30437 .. => .stampsInspection30437
  | .stampsInspection30449 .. => .stampsInspection30449
  | .stampsInspection30454 .. => .stampsInspection30454
  | .stampsInspection30474 .. => .stampsInspection30474
  | .stampsInspection30475 .. => .stampsInspection30475
  | .stampsInspection30482 .. => .stampsInspection30482
  | .stampsInspection30101_7 .. => .stampsInspection30101_7
  | .stampsInspection30473_5 .. => .stampsInspection30473_5
  | .stampsInspection30474_1 .. => .stampsInspection30474_1
  | .stampsInspection30474_5 .. => .stampsInspection30474_5

theorem stampLicensing_every_paragraph (x : StampLicensingQuestion) :
    coveredRows (stampLicensingPlan x) (stampLicensingCode x).words ∧
    consequence ⟨stampLicensingCode x,some true,.stampLicensing x⟩ = .effect (.stampLicensing (decidePlan (stampLicensingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def listedTobaccoBrandsCode : ListedTobaccoBrandsQuestion → Code
  | .manufacturerListing30165_1 .. => .manufacturerListing30165_1
  | .manufacturerListing30165_2 .. => .manufacturerListing30165_2
  | .manufacturerListing30177_5 .. => .manufacturerListing30177_5

theorem listedTobaccoBrands_every_paragraph (x : ListedTobaccoBrandsQuestion) :
    coveredRows (listedTobaccoBrandsPlan x) (listedTobaccoBrandsCode x).words ∧
    consequence ⟨listedTobaccoBrandsCode x,some true,.listedTobaccoBrands x⟩ = .effect (.listedTobaccoBrands (decidePlan (listedTobaccoBrandsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessedAssetCode : AssessedAssetQuestion → Code
  | .assetBase104 .. => .assetBase104
  | .assetBase110 .. => .assetBase110
  | .assetBase123 .. => .assetBase123
  | .assetBase126 .. => .assetBase126
  | .assetBase129 .. => .assetBase129
  | .assetBase130 .. => .assetBase130
  | .assetBase134 .. => .assetBase134
  | .assetBase135 .. => .assetBase135
  | .assetBase212 .. => .assetBase212
  | .assetBase105A .. => .assetBase105A
  | .assetBase105B .. => .assetBase105B
  | .assetBase106A .. => .assetBase106A
  | .assetBase106B .. => .assetBase106B
  | .assetBase109_6 .. => .assetBase109_6
  | .assetBase110_1 .. => .assetBase110_1

theorem assessedAsset_every_paragraph (x : AssessedAssetQuestion) :
    coveredRows (assessedAssetPlan x) (assessedAssetCode x).words ∧
    consequence ⟨assessedAssetCode x,some true,.assessedAsset x⟩ = .effect (.assessedAsset (decidePlan (assessedAssetPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicPropertyTenureCode : PublicPropertyTenureQuestion → Code
  | .publicLease107 .. => .publicLease107
  | .publicLease107_1 .. => .publicLease107_1
  | .publicLease107_2 .. => .publicLease107_2
  | .publicLease107_3 .. => .publicLease107_3
  | .publicLease107_4 .. => .publicLease107_4
  | .publicLease107_6 .. => .publicLease107_6
  | .publicLease107_7 .. => .publicLease107_7
  | .publicLease107_8 .. => .publicLease107_8
  | .publicLease107_9 .. => .publicLease107_9

theorem publicPropertyTenure_every_paragraph (x : PublicPropertyTenureQuestion) :
    coveredRows (publicPropertyTenurePlan x) (publicPropertyTenureCode x).words ∧
    consequence ⟨publicPropertyTenureCode x,some true,.publicPropertyTenure x⟩ = .effect (.publicPropertyTenure (decidePlan (publicPropertyTenurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ownerTaxReliefCode : OwnerTaxReliefQuestion → Code
  | .residenceBill205 .. => .residenceBill205
  | .residenceBill218 .. => .residenceBill218
  | .residenceBill205_5A .. => .residenceBill205_5A
  | .residenceBill205_5 .. => .residenceBill205_5
  | .residenceBill205_5_1 .. => .residenceBill205_5_1
  | .residenceBill218_2 .. => .residenceBill218_2
  | .residenceBill218_3 .. => .residenceBill218_3
  | .residenceBill218_4 .. => .residenceBill218_4
  | .residenceBill218_6 .. => .residenceBill218_6

theorem ownerTaxRelief_every_paragraph (x : OwnerTaxReliefQuestion) :
    coveredRows (ownerTaxReliefPlan x) (ownerTaxReliefCode x).words ∧
    consequence ⟨ownerTaxReliefCode x,some true,.ownerTaxRelief x⟩ = .effect (.ownerTaxRelief (decidePlan (ownerTaxReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def damagedAssessmentCode : DamagedAssessmentQuestion → Code
  | .damagedRoll170 .. => .damagedRoll170
  | .damagedRoll171 .. => .damagedRoll171
  | .damagedRoll170_1 .. => .damagedRoll170_1
  | .damagedRoll171_5 .. => .damagedRoll171_5
  | .damagedRoll172_1 .. => .damagedRoll172_1

theorem damagedAssessment_every_paragraph (x : DamagedAssessmentQuestion) :
    coveredRows (damagedAssessmentPlan x) (damagedAssessmentCode x).words ∧
    consequence ⟨damagedAssessmentCode x,some true,.damagedAssessment x⟩ = .effect (.damagedAssessment (decidePlan (damagedAssessmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyAssessmentCode : AgencyAssessmentQuestion → Code
  | .civicAsset202 .. => .civicAsset202
  | .civicAsset203 .. => .civicAsset203
  | .civicAsset201_1 .. => .civicAsset201_1
  | .civicAsset201_2 .. => .civicAsset201_2
  | .civicAsset201_3 .. => .civicAsset201_3
  | .civicAsset201_4 .. => .civicAsset201_4
  | .civicAsset201_5 .. => .civicAsset201_5
  | .civicAsset201_6 .. => .civicAsset201_6
  | .civicAsset202_2 .. => .civicAsset202_2
  | .civicAsset202_5 .. => .civicAsset202_5

theorem agencyAssessment_every_paragraph (x : AgencyAssessmentQuestion) :
    coveredRows (agencyAssessmentPlan x) (agencyAssessmentCode x).words ∧
    consequence ⟨agencyAssessmentCode x,some true,.agencyAssessment x⟩ = .effect (.agencyAssessment (decidePlan (agencyAssessmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def civicPropertyRightsCode : CivicPropertyRightsQuestion → Code
  | .communityUse207 .. => .communityUse207
  | .communityUse221 .. => .communityUse221
  | .communityUse206_1 .. => .communityUse206_1
  | .communityUse207_1 .. => .communityUse207_1
  | .communityUse213_5 .. => .communityUse213_5
  | .communityUse213_7 .. => .communityUse213_7
  | .communityUse215_1 .. => .communityUse215_1
  | .communityUse225_5 .. => .communityUse225_5

theorem civicPropertyRights_every_paragraph (x : CivicPropertyRightsQuestion) :
    coveredRows (civicPropertyRightsPlan x) (civicPropertyRightsCode x).words ∧
    consequence ⟨civicPropertyRightsCode x,some true,.civicPropertyRights x⟩ = .effect (.civicPropertyRights (decidePlan (civicPropertyRightsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .distributorTax30008 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30008 (rollMarkup 20))
  | .distributorTax30011 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30011 (rollMarkup 20))
  | .distributorTax30014 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30014 (rollMarkup 20))
  | .distributorTax30016 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30016 (rollMarkup 20))
  | .distributorTax30018 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30018 (rollMarkup 20))
  | .distributorTax30102 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30102 (rollMarkup 20))
  | .distributorTax30108 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30108 (rollMarkup 20))
  | .distributorTax30111 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30111 (rollMarkup 20))
  | .distributorTax30121 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30121 (otherMarkup 7))
  | .distributorTax30123 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30123 (otherMarkup 7))
  | .distributorTax30182 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30182 (rollMarkup 20))
  | .distributorTax30183 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30183 (rollMarkup 20))
  | .distributorTax30211 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30211 (rollMarkup 20))
  | .distributorTax30005_5 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30005_5 (otherMarkup 7))
  | .distributorTax30103_5 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30103_5 (rollMarkup 20))
  | .distributorTax30130_50 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30130_50 (rollMarkup 20))
  | .distributorTax30130_51 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30130_51 (rollMarkup 20))
  | .distributorTax30130_52 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30130_52 (rollMarkup 20))
  | .distributorTax30131_1 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30131_1 (rollMarkup 20))
  | .distributorTax30131_2 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30131_2 (rollMarkup 20))
  | .distributorTax30176_1 => interpretationOf library exciseDistributorCode exciseDistributorPlan
      .exciseDistributor .exciseDistributor exciseDistributor_every_paragraph (.distributorTax30176_1 (rollMarkup 20))
  | .vaporSale31001 => interpretationOf library vaporRetailCode vaporRetailPlan
      .vaporRetail .vaporRetail vaporRetail_every_paragraph (.vaporSale31001 (nicotineTicket true))
  | .vaporSale31002 => interpretationOf library vaporRetailCode vaporRetailPlan
      .vaporRetail .vaporRetail vaporRetail_every_paragraph (.vaporSale31002 (nicotineTicket true))
  | .vaporSale31004 => interpretationOf library vaporRetailCode vaporRetailPlan
      .vaporRetail .vaporRetail vaporRetail_every_paragraph (.vaporSale31004 (nicotineTicket true))
  | .vaporSale31005 => interpretationOf library vaporRetailCode vaporRetailPlan
      .vaporRetail .vaporRetail vaporRetail_every_paragraph (.vaporSale31005 (nicotineTicket true))
  | .vaporSale31008 => interpretationOf library vaporRetailCode vaporRetailPlan
      .vaporRetail .vaporRetail vaporRetail_every_paragraph (.vaporSale31008 (nicotineTicket true))
  | .tobaccoFund30122 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30122 (allocateSticks 2000000000))
  | .tobaccoFund30124 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30124 (allocateSticks 2000000000))
  | .tobaccoFund30461 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30461 (allocateSticks 2000000000))
  | .tobaccoFund30462 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30462 (allocateSticks 2000000000))
  | .tobaccoFund30130_53 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30130_53 (allocateSticks 2000000000))
  | .tobaccoFund30130_54 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30130_54 (allocateSticks 2000000000))
  | .tobaccoFund30130_55 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30130_55 (allocateSticks 2000000000))
  | .tobaccoFund30130_56 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30130_56 (allocateSticks 2000000000))
  | .tobaccoFund30130_57 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30130_57 (allocateSticks 2000000000))
  | .tobaccoFund30130_58 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30130_58 (allocateSticks 2000000000))
  | .tobaccoFund30131_4 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30131_4 (allocateSticks 2000000000))
  | .tobaccoFund30461_6 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30461_6 (allocateSticks 2000000000))
  | .tobaccoFund30462_1 => interpretationOf library smokeAllocationsCode smokeAllocationsPlan
      .smokeAllocations .smokeAllocations smokeAllocations_every_paragraph (.tobaccoFund30462_1 (allocateSticks 2000000000))
  | .stampsInspection30162 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30162 (noticeThreshold 12200))
  | .stampsInspection30163 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30163 (noticeThreshold 12200))
  | .stampsInspection30168 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30168 (noticeThreshold 12200))
  | .stampsInspection30435 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30435 (noticeThreshold 12200))
  | .stampsInspection30436 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30436 (noticeThreshold 12200))
  | .stampsInspection30437 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30437 (noticeThreshold 12200))
  | .stampsInspection30449 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30449 (noticeThreshold 12200))
  | .stampsInspection30454 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30454 (noticeThreshold 12200))
  | .stampsInspection30474 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30474 (noticeThreshold 12200))
  | .stampsInspection30475 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30475 (noticeThreshold 12200))
  | .stampsInspection30482 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30482 (noticeThreshold 12200))
  | .stampsInspection30101_7 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30101_7 (noticeThreshold 12200))
  | .stampsInspection30473_5 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30473_5 (noticeThreshold 12200))
  | .stampsInspection30474_1 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30474_1 (noticeThreshold 12200))
  | .stampsInspection30474_5 => interpretationOf library stampLicensingCode stampLicensingPlan
      .stampLicensing .stampLicensing stampLicensing_every_paragraph (.stampsInspection30474_5 (noticeThreshold 12200))
  | .manufacturerListing30165_1 => interpretationOf library listedTobaccoBrandsCode listedTobaccoBrandsPlan
      .listedTobaccoBrands .listedTobaccoBrands listedTobaccoBrands_every_paragraph (.manufacturerListing30165_1 (noticeAndCredit 59))
  | .manufacturerListing30165_2 => interpretationOf library listedTobaccoBrandsCode listedTobaccoBrandsPlan
      .listedTobaccoBrands .listedTobaccoBrands listedTobaccoBrands_every_paragraph (.manufacturerListing30165_2 (noticeAndCredit 59))
  | .manufacturerListing30177_5 => interpretationOf library listedTobaccoBrandsCode listedTobaccoBrandsPlan
      .listedTobaccoBrands .listedTobaccoBrands listedTobaccoBrands_every_paragraph (.manufacturerListing30177_5 dutyBeforeNotice)
  | .assetBase104 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase104 (assessedParcel false))
  | .assetBase110 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase110 (assessedParcel false))
  | .assetBase123 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase123 (assessedParcel false))
  | .assetBase126 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase126 (assessedParcel false))
  | .assetBase129 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase129 (assessedParcel false))
  | .assetBase130 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase130 (assessedParcel false))
  | .assetBase134 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase134 (assessedParcel false))
  | .assetBase135 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase135 (assessedParcel false))
  | .assetBase212 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase212 (assessedParcel false))
  | .assetBase105A => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase105A (assessedParcel false))
  | .assetBase105B => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase105B (assessedParcel false))
  | .assetBase106A => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase106A (assessedParcel false))
  | .assetBase106B => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase106B (assessedParcel false))
  | .assetBase109_6 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase109_6 (assessedParcel false))
  | .assetBase110_1 => interpretationOf library assessedAssetCode assessedAssetPlan
      .assessedAsset .assessedAsset assessedAsset_every_paragraph (.assetBase110_1 (assessedParcel false))
  | .publicLease107 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107 (rentalOnBase false))
  | .publicLease107_1 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107_1 {legacy := some (Parcel.createdBefore false 0 false)})
  | .publicLease107_2 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107_2 (oilTitle 0))
  | .publicLease107_3 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107_3 (oilTitle 26))
  | .publicLease107_4 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107_4 (rentalOnBase true))
  | .publicLease107_6 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107_6 (rentalOnBase false))
  | .publicLease107_7 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107_7 {franchise := some ⟨true,true,false,true,5800⟩})
  | .publicLease107_8 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107_8 {term := some (Parcel.exemptLease true)})
  | .publicLease107_9 => interpretationOf library publicPropertyTenureCode publicPropertyTenurePlan
      .publicPropertyTenure .publicPropertyTenure publicPropertyTenure_every_paragraph (.publicLease107_9 landingLease)
  | .residenceBill205 => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill205 {campaign := some (.conflict 25 ⟨1975,5,8⟩)})
  | .residenceBill218 => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill218 assessedOwner)
  | .residenceBill205_5A => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill205_5A (veteranTitle 2025 620000 78718))
  | .residenceBill205_5 => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill205_5 (displacedVeteran 2026))
  | .residenceBill205_5_1 => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill205_5_1 (veteranTitle 2027 750000 83474))
  | .residenceBill218_2 => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill218_2 (pastDwelling "Humboldt" .humboldt))
  | .residenceBill218_3 => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill218_3 (pastDwelling "Imperial" .imperial))
  | .residenceBill218_4 => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill218_4 (pastDwelling "Kern" .kern))
  | .residenceBill218_6 => interpretationOf library ownerTaxReliefCode ownerTaxReliefPlan
      .ownerTaxRelief .ownerTaxRelief ownerTaxRelief_every_paragraph (.residenceBill218_6 (pastDwelling "San Mateo" .sanMateo))
  | .damagedRoll170 => interpretationOf library damagedAssessmentCode damagedAssessmentPlan
      .damagedAssessment .damagedAssessment damagedAssessment_every_paragraph (.damagedRoll170 (januaryRelief true))
  | .damagedRoll171 => interpretationOf library damagedAssessmentCode damagedAssessmentPlan
      .damagedAssessment .damagedAssessment damagedAssessment_every_paragraph (.damagedRoll171 {unrest := some ⟨true,true,true,false,true,true,true,true,900⟩})
  | .damagedRoll170_1 => interpretationOf library damagedAssessmentCode damagedAssessmentPlan
      .damagedAssessment .damagedAssessment damagedAssessment_every_paragraph (.damagedRoll170_1 (canyonReview 26400))
  | .damagedRoll171_5 => interpretationOf library damagedAssessmentCode damagedAssessmentPlan
      .damagedAssessment .damagedAssessment damagedAssessment_every_paragraph (.damagedRoll171_5 (januaryRelief false))
  | .damagedRoll172_1 => interpretationOf library damagedAssessmentCode damagedAssessmentPlan
      .damagedAssessment .damagedAssessment damagedAssessment_every_paragraph (.damagedRoll172_1 {mobile := some (DamageLaw.manufactured true)})
  | .civicAsset202 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset202 (collegeBookshop false))
  | .civicAsset203 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset203 (collegeBookshop false))
  | .civicAsset201_1 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset201_1 {agency := {owner := .transit, nonprofit := true, soleInterest := true}})
  | .civicAsset201_2 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset201_2 {agency := {owner := .countyFair, nonprofit := true, fairByCountyContract := true, countyPropertyUsedForFair := true}})
  | .civicAsset201_3 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset201_3 (municipalBuilding 750001))
  | .civicAsset201_4 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset201_4 {agency := {owner := .palmSpringsConvention, nonprofit := true, soleInterest := true, palmFeeLeasedToCity := true, conventionOrRelatedUses := true}})
  | .civicAsset201_5 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset201_5 (authorityFacility 2025))
  | .civicAsset201_6 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset201_6 {agency := {owner := .venturaPort, nonprofit := true, irrevocablePortDedication := true, onlyPublic := true, withinBoundaries := true}})
  | .civicAsset202_2 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset202_2 {freePublicLibraryOrMuseum := true, leasedEligibleProperty := true, lessorClaimed := true, taxSavingsCents := 75000})
  | .civicAsset202_5 => interpretationOf library agencyAssessmentCode agencyAssessmentPlan
      .agencyAssessment .agencyAssessment agencyAssessment_every_paragraph (.civicAsset202_5 {division8PersonaltyCollegeOrAuthorizedAuxiliary := true})
  | .communityUse207 => interpretationOf library civicPropertyRightsCode civicPropertyRightsPlan
      .civicPropertyRights .civicPropertyRights civicPropertyRights_every_paragraph (.communityUse207 (communityCenter 45))
  | .communityUse221 => interpretationOf library civicPropertyRightsCode civicPropertyRightsPlan
      .civicPropertyRights .civicPropertyRights civicPropertyRights_every_paragraph (.communityUse221 {nursery := some ⟨true,false,true,false⟩})
  | .communityUse206_1 => interpretationOf library civicPropertyRightsCode civicPropertyRightsPlan
      .civicPropertyRights .civicPropertyRights civicPropertyRights_every_paragraph (.communityUse206_1 (communityCenter 45))
  | .communityUse207_1 => interpretationOf library civicPropertyRightsCode civicPropertyRightsPlan
      .civicPropertyRights .civicPropertyRights civicPropertyRights_every_paragraph (.communityUse207_1 (communityCenter 45))
  | .communityUse213_5 => interpretationOf library civicPropertyRightsCode civicPropertyRightsPlan
      .civicPropertyRights .civicPropertyRights civicPropertyRights_every_paragraph (.communityUse213_5 (communityCenter 45))
  | .communityUse213_7 => interpretationOf library civicPropertyRightsCode civicPropertyRightsPlan
      .civicPropertyRights .civicPropertyRights civicPropertyRights_every_paragraph (.communityUse213_7 licensedVolunteers)
  | .communityUse215_1 => interpretationOf library civicPropertyRightsCode civicPropertyRightsPlan
      .civicPropertyRights .civicPropertyRights civicPropertyRights_every_paragraph (.communityUse215_1 {charity := some nonprofitCenter, veteransCharteredOrganization := true, veteransConstitutionMet := true, onlyCharitableBuildingAndNecessaryLand := true})
  | .communityUse225_5 => interpretationOf library civicPropertyRightsCode civicPropertyRightsPlan
      .civicPropertyRights .civicPropertyRights civicPropertyRights_every_paragraph (.communityUse225_5 {broadcast := some ⟨true,false,false,2500,10000⟩})

def catalog : List Code := [
  .distributorTax30008, .distributorTax30011, .distributorTax30014, .distributorTax30016, .distributorTax30018,
  .distributorTax30102, .distributorTax30108, .distributorTax30111, .distributorTax30121, .distributorTax30123,
  .distributorTax30182, .distributorTax30183, .distributorTax30211, .distributorTax30005_5, .distributorTax30103_5,
  .distributorTax30130_50, .distributorTax30130_51, .distributorTax30130_52, .distributorTax30131_1, .distributorTax30131_2,
  .distributorTax30176_1, .vaporSale31001, .vaporSale31002, .vaporSale31004, .vaporSale31005,
  .vaporSale31008, .tobaccoFund30122, .tobaccoFund30124, .tobaccoFund30461, .tobaccoFund30462,
  .tobaccoFund30130_53, .tobaccoFund30130_54, .tobaccoFund30130_55, .tobaccoFund30130_56, .tobaccoFund30130_57,
  .tobaccoFund30130_58, .tobaccoFund30131_4, .tobaccoFund30461_6, .tobaccoFund30462_1, .stampsInspection30162,
  .stampsInspection30163, .stampsInspection30168, .stampsInspection30435, .stampsInspection30436, .stampsInspection30437,
  .stampsInspection30449, .stampsInspection30454, .stampsInspection30474, .stampsInspection30475, .stampsInspection30482,
  .stampsInspection30101_7, .stampsInspection30473_5, .stampsInspection30474_1, .stampsInspection30474_5, .manufacturerListing30165_1,
  .manufacturerListing30165_2, .manufacturerListing30177_5, .assetBase104, .assetBase110, .assetBase123,
  .assetBase126, .assetBase129, .assetBase130, .assetBase134, .assetBase135,
  .assetBase212, .assetBase105A, .assetBase105B, .assetBase106A, .assetBase106B,
  .assetBase109_6, .assetBase110_1, .publicLease107, .publicLease107_1, .publicLease107_2,
  .publicLease107_3, .publicLease107_4, .publicLease107_6, .publicLease107_7, .publicLease107_8,
  .publicLease107_9, .residenceBill205, .residenceBill218, .residenceBill205_5A, .residenceBill205_5,
  .residenceBill205_5_1, .residenceBill218_2, .residenceBill218_3, .residenceBill218_4, .residenceBill218_6,
  .damagedRoll170, .damagedRoll171, .damagedRoll170_1, .damagedRoll171_5, .damagedRoll172_1,
  .civicAsset202, .civicAsset203, .civicAsset201_1, .civicAsset201_2, .civicAsset201_3,
  .civicAsset201_4, .civicAsset201_5, .civicAsset201_6, .civicAsset202_2, .civicAsset202_5,
  .communityUse207, .communityUse221, .communityUse206_1, .communityUse207_1, .communityUse213_5,
  .communityUse213_7, .communityUse215_1, .communityUse225_5]
end TaxLaw.BusinessCreditsExciseDistributorLaw

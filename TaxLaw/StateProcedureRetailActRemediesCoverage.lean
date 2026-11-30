import TaxLaw.StateProcedureRetailActRemediesRules
namespace TaxLaw.StateProcedureRetailActRemediesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def retailActRemediesCode : RetailActRemediesQuestion → Code
  | .ca7056x6 .. => .ca7056x6
  | .ca7094 .. => .ca7094
  | .ca7094x1 .. => .ca7094x1
  | .ca7096 .. => .ca7096
  | .ca7099 .. => .ca7099
  | .ca7099x1 .. => .ca7099x1

theorem retailActRemedies_every_paragraph (x : RetailActRemediesQuestion) :
    coveredRows (retailActRemediesPlan x) (retailActRemediesCode x).words ∧
    consequence ⟨retailActRemediesCode x,some true,.retailActRemedies x⟩ = .effect (.retailActRemedies (decidePlan (retailActRemediesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailActLatePaymentCode : RetailActLatePaymentQuestion → Code
  | .ca6593x5 .. => .ca6593x5
  | .ca6596 .. => .ca6596
  | .ca6597 .. => .ca6597

theorem retailActLatePayment_every_paragraph (x : RetailActLatePaymentQuestion) :
    coveredRows (retailActLatePaymentPlan x) (retailActLatePaymentCode x).words ∧
    consequence ⟨retailActLatePaymentCode x,some true,.retailActLatePayment x⟩ = .effect (.retailActLatePayment (decidePlan (retailActLatePaymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def retailRewardCeilingsCode : RetailRewardCeilingsQuestion → Code
  | .ca7060 .. => .ca7060

theorem retailRewardCeilings_every_paragraph (x : RetailRewardCeilingsQuestion) :
    coveredRows (retailRewardCeilingsPlan x) (retailRewardCeilingsCode x).words ∧
    consequence ⟨retailRewardCeilingsCode x,some true,.retailRewardCeilings x⟩ = .effect (.retailRewardCeilings (decidePlan (retailRewardCeilingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def liabilityAtSuccessionCode : LiabilityAtSuccessionQuestion → Code
  | .ca6814 .. => .ca6814
  | .ca6829 .. => .ca6829
  | .ca6829x5 .. => .ca6829x5

theorem liabilityAtSuccession_every_paragraph (x : LiabilityAtSuccessionQuestion) :
    coveredRows (liabilityAtSuccessionPlan x) (liabilityAtSuccessionCode x).words ∧
    consequence ⟨liabilityAtSuccessionCode x,some true,.liabilityAtSuccession x⟩ = .effect (.liabilityAtSuccession (decidePlan (liabilityAtSuccessionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def salesCollectionTermsCode : SalesCollectionTermsQuestion → Code
  | .ca6832 .. => .ca6832
  | .ca6833 .. => .ca6833
  | .ca6834 .. => .ca6834
  | .ca6902x4 .. => .ca6902x4
  | .ca6964 .. => .ca6964

theorem salesCollectionTerms_every_paragraph (x : SalesCollectionTermsQuestion) :
    coveredRows (salesCollectionTermsPlan x) (salesCollectionTermsCode x).words ∧
    consequence ⟨salesCollectionTermsCode x,some true,.salesCollectionTerms x⟩ = .effect (.salesCollectionTerms (decidePlan (salesCollectionTermsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundNoticeWaiverCode : RefundNoticeWaiverQuestion → Code
  | .ca6933 .. => .ca6933

theorem refundNoticeWaiver_every_paragraph (x : RefundNoticeWaiverQuestion) :
    coveredRows (refundNoticeWaiverPlan x) (refundNoticeWaiverCode x).words ∧
    consequence ⟨refundNoticeWaiverCode x,some true,.refundNoticeWaiver x⟩ = .effect (.refundNoticeWaiver (decidePlan (refundNoticeWaiverPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def salesRepaymentRemediesCode : SalesRepaymentRemediesQuestion → Code
  | .ca6902x2 .. => .ca6902x2
  | .ca6903 .. => .ca6903
  | .ca6909 .. => .ca6909
  | .ca6961 .. => .ca6961
  | .ca7153x6 .. => .ca7153x6
  | .ca7155 .. => .ca7155

theorem salesRepaymentRemedies_every_paragraph (x : SalesRepaymentRemediesQuestion) :
    coveredRows (salesRepaymentRemediesPlan x) (salesRepaymentRemediesCode x).words ∧
    consequence ⟨salesRepaymentRemediesCode x,some true,.salesRepaymentRemedies x⟩ = .effect (.salesRepaymentRemedies (decidePlan (salesRepaymentRemediesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mainStreetRetailElectionsCode : MainStreetRetailElectionsQuestion → Code
  | .ca6902x8 .. => .ca6902x8
  | .ca6902x10 .. => .ca6902x10
  | .ca6902x7 .. => .ca6902x7
  | .ca6902x9 .. => .ca6902x9

theorem mainStreetRetailElections_every_paragraph (x : MainStreetRetailElectionsQuestion) :
    coveredRows (mainStreetRetailElectionsPlan x) (mainStreetRetailElectionsCode x).words ∧
    consequence ⟨mainStreetRetailElectionsCode x,some true,.mainStreetRetailElections x⟩ = .effect (.mainStreetRetailElections (decidePlan (mainStreetRetailElectionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def studioRetailElectionCode : StudioRetailElectionQuestion → Code
  | .ca6902x5 .. => .ca6902x5

theorem studioRetailElection_every_paragraph (x : StudioRetailElectionQuestion) :
    coveredRows (studioRetailElectionPlan x) (studioRetailElectionCode x).words ∧
    consequence ⟨studioRetailElectionCode x,some true,.studioRetailElection x⟩ = .effect (.studioRetailElection (decidePlan (studioRetailElectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateSalesAccountsCode : StateSalesAccountsQuestion → Code
  | .ca7102 .. => .ca7102
  | .ca7102x1 .. => .ca7102x1

theorem stateSalesAccounts_every_paragraph (x : StateSalesAccountsQuestion) :
    coveredRows (stateSalesAccountsPlan x) (stateSalesAccountsCode x).words ∧
    consequence ⟨stateSalesAccountsCode x,some true,.stateSalesAccounts x⟩ = .effect (.stateSalesAccounts (decidePlan (stateSalesAccountsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def historicEventSalesCode : HistoricEventSalesQuestion → Code
  | .ca7103 .. => .ca7103

theorem historicEventSales_every_paragraph (x : HistoricEventSalesQuestion) :
    coveredRows (historicEventSalesPlan x) (historicEventSalesCode x).words ∧
    consequence ⟨historicEventSalesCode x,some true,.historicEventSales x⟩ = .effect (.historicEventSales (decidePlan (historicEventSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def motorReceiptDistributionCode : MotorReceiptDistributionQuestion → Code
  | .ca7104 .. => .ca7104
  | .ca7104x2 .. => .ca7104x2
  | .ca7104x3 .. => .ca7104x3
  | .ca7104x4 .. => .ca7104x4
  | .ca7105x1 .. => .ca7105x1
  | .ca7105 .. => .ca7105
  | .ca7106 .. => .ca7106

theorem motorReceiptDistribution_every_paragraph (x : MotorReceiptDistributionQuestion) :
    coveredRows (motorReceiptDistributionPlan x) (motorReceiptDistributionCode x).words ∧
    consequence ⟨motorReceiptDistributionCode x,some true,.motorReceiptDistribution x⟩ = .effect (.motorReceiptDistribution (decidePlan (motorReceiptDistributionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyPartitionOfParcelsCode : CountyPartitionOfParcelsQuestion → Code
  | .ca2801 .. => .ca2801
  | .ca2802 .. => .ca2802
  | .ca4131 .. => .ca4131
  | .ca4132 .. => .ca4132
  | .ca2821 .. => .ca2821
  | .ca4151 .. => .ca4151
  | .ca2823 .. => .ca2823
  | .ca4153 .. => .ca4153

theorem countyPartitionOfParcels_every_paragraph (x : CountyPartitionOfParcelsQuestion) :
    coveredRows (countyPartitionOfParcelsPlan x) (countyPartitionOfParcelsCode x).words ∧
    consequence ⟨countyPartitionOfParcelsCode x,some true,.countyPartitionOfParcels x⟩ = .effect (.countyPartitionOfParcels (decidePlan (countyPartitionOfParcelsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def parcelLevyAndRedemptionCode : ParcelLevyAndRedemptionQuestion → Code
  | .ca2811 .. => .ca2811
  | .ca2825 .. => .ca2825
  | .ca2826 .. => .ca2826
  | .ca4141 .. => .ca4141
  | .ca4154 .. => .ca4154
  | .ca4155 .. => .ca4155
  | .ca4156 .. => .ca4156
  | .ca4157 .. => .ca4157
  | .ca4102 .. => .ca4102
  | .ca4103 .. => .ca4103

theorem parcelLevyAndRedemption_every_paragraph (x : ParcelLevyAndRedemptionQuestion) :
    coveredRows (parcelLevyAndRedemptionPlan x) (parcelLevyAndRedemptionCode x).words ∧
    consequence ⟨parcelLevyAndRedemptionCode x,some true,.parcelLevyAndRedemption x⟩ = .effect (.parcelLevyAndRedemption (decidePlan (parcelLevyAndRedemptionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contactAndCorrectionCode : ContactAndCorrectionQuestion → Code
  | .ca3704x7 .. => .ca3704x7
  | .ca4112 .. => .ca4112
  | .ca4114 .. => .ca4114
  | .ca4115 .. => .ca4115

theorem contactAndCorrection_every_paragraph (x : ContactAndCorrectionQuestion) :
    coveredRows (contactAndCorrectionPlan x) (contactAndCorrectionCode x).words ∧
    consequence ⟨contactAndCorrectionCode x,some true,.contactAndCorrection x⟩ = .effect (.contactAndCorrection (decidePlan (contactAndCorrectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def planForParcelRedemptionCode : PlanForParcelRedemptionQuestion → Code
  | .ca4143 .. => .ca4143
  | .ca4186 .. => .ca4186
  | .ca4216 .. => .ca4216
  | .ca4217 .. => .ca4217
  | .ca4218 .. => .ca4218
  | .ca4220 .. => .ca4220
  | .ca4221 .. => .ca4221
  | .ca4225 .. => .ca4225
  | .ca4222x5 .. => .ca4222x5

theorem planForParcelRedemption_every_paragraph (x : PlanForParcelRedemptionQuestion) :
    coveredRows (planForParcelRedemptionPlan x) (planForParcelRedemptionCode x).words ∧
    consequence ⟨planForParcelRedemptionCode x,some true,.planForParcelRedemption x⟩ = .effect (.planForParcelRedemption (decidePlan (planForParcelRedemptionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def propertyPaymentRecordsCode : PropertyPaymentRecordsQuestion → Code
  | .ca2781x5 .. => .ca2781x5
  | .ca2852 .. => .ca2852
  | .ca2855 .. => .ca2855
  | .ca4377 .. => .ca4377
  | .ca4104 .. => .ca4104
  | .ca4105x2 .. => .ca4105x2
  | .ca4106 .. => .ca4106
  | .ca4109 .. => .ca4109
  | .ca4109x5 .. => .ca4109x5
  | .ca4108 .. => .ca4108
  | .ca4108x5 .. => .ca4108x5

theorem propertyPaymentRecords_every_paragraph (x : PropertyPaymentRecordsQuestion) :
    coveredRows (propertyPaymentRecordsPlan x) (propertyPaymentRecordsCode x).words ∧
    consequence ⟨propertyPaymentRecordsCode x,some true,.propertyPaymentRecords x⟩ = .effect (.propertyPaymentRecords (decidePlan (propertyPaymentRecordsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def parcelSalePowerCode : ParcelSalePowerQuestion → Code
  | .ca3691 .. => .ca3691
  | .ca3691x1 .. => .ca3691x1
  | .ca3691x2 .. => .ca3691x2
  | .ca3692x4 .. => .ca3692x4
  | .ca3772x5 .. => .ca3772x5

theorem parcelSalePower_every_paragraph (x : ParcelSalePowerQuestion) :
    coveredRows (parcelSalePowerPlan x) (parcelSalePowerCode x).words ∧
    consequence ⟨parcelSalePowerCode x,some true,.parcelSalePower x⟩ = .effect (.parcelSalePower (decidePlan (parcelSalePowerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicationOfDefaultsCode : PublicationOfDefaultsQuestion → Code
  | .ca3351 .. => .ca3351
  | .ca3352 .. => .ca3352
  | .ca3371 .. => .ca3371
  | .ca3372 .. => .ca3372
  | .ca3361 .. => .ca3361
  | .ca3362 .. => .ca3362
  | .ca3363 .. => .ca3363
  | .ca3373 .. => .ca3373
  | .ca3381 .. => .ca3381
  | .ca3382 .. => .ca3382
  | .ca3385 .. => .ca3385
  | .ca3702 .. => .ca3702

theorem publicationOfDefaults_every_paragraph (x : PublicationOfDefaultsQuestion) :
    coveredRows (publicationOfDefaultsPlan x) (publicationOfDefaultsCode x).words ∧
    consequence ⟨publicationOfDefaultsCode x,some true,.publicationOfDefaults x⟩ = .effect (.publicationOfDefaults (decidePlan (publicationOfDefaultsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mailedAuctionConditionsCode : MailedAuctionConditionsQuestion → Code
  | .ca3365 .. => .ca3365
  | .ca3701 .. => .ca3701
  | .ca3704 .. => .ca3704
  | .ca3799 .. => .ca3799
  | .ca3375 .. => .ca3375
  | .ca3376 .. => .ca3376
  | .ca3452 .. => .ca3452
  | .ca3456 .. => .ca3456
  | .ca3441 .. => .ca3441

theorem mailedAuctionConditions_every_paragraph (x : MailedAuctionConditionsQuestion) :
    coveredRows (mailedAuctionConditionsPlan x) (mailedAuctionConditionsCode x).words ∧
    consequence ⟨mailedAuctionConditionsCode x,some true,.mailedAuctionConditions x⟩ = .effect (.mailedAuctionConditions (decidePlan (mailedAuctionConditionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca7056x6 => interpretationOf library retailActRemediesCode retailActRemediesPlan
      .retailActRemedies .retailActRemedies retailActRemedies_every_paragraph (.ca7056x6 (secondaryUse 5))
  | .ca7094 => interpretationOf library retailActRemediesCode retailActRemediesPlan
      .retailActRemedies .retailActRemedies retailActRemedies_every_paragraph (.ca7094 welfareExample)
  | .ca7094x1 => interpretationOf library retailActRemediesCode retailActRemediesPlan
      .retailActRemedies .retailActRemedies retailActRemedies_every_paragraph (.ca7094x1 facilitatingReturn)
  | .ca7096 => interpretationOf library retailActRemediesCode retailActRemediesPlan
      .retailActRemedies .retailActRemedies retailActRemedies_every_paragraph (.ca7096 bankExample)
  | .ca7099 => interpretationOf library retailActRemediesCode retailActRemediesPlan
      .retailActRemedies .retailActRemedies retailActRemedies_every_paragraph (.ca7099 retailInjury)
  | .ca7099x1 => interpretationOf library retailActRemediesCode retailActRemediesPlan
      .retailActRemedies .retailActRemedies retailActRemedies_every_paragraph (.ca7099x1 beforeEqualizationBoard)
  | .ca6593x5 => interpretationOf library retailActLatePaymentCode retailActLatePaymentPlan
      .retailActLatePayment .retailActLatePayment retailActLatePayment_every_paragraph (.ca6593x5 ⟨staffError,false,false⟩)
  | .ca6596 => interpretationOf library retailActLatePaymentCode retailActLatePaymentPlan
      .retailActLatePayment .retailActLatePayment retailActLatePayment_every_paragraph (.ca6596 ⟨paymentAdvice,false,false⟩)
  | .ca6597 => interpretationOf library retailActLatePaymentCode retailActLatePaymentPlan
      .retailActLatePayment .retailActLatePayment retailActLatePayment_every_paragraph (.ca6597 (missedReimbursement 600001))
  | .ca7060 => interpretationOf library retailRewardCeilingsCode retailRewardCeilingsPlan
      .retailRewardCeilings .retailRewardCeilings retailRewardCeilings_every_paragraph (.ca7060 tipsReceived)
  | .ca6814 => interpretationOf library liabilityAtSuccessionCode liabilityAtSuccessionPlan
      .liabilityAtSuccession .liabilityAtSuccession liabilityAtSuccession_every_paragraph (.ca6814 successorRequest)
  | .ca6829 => interpretationOf library liabilityAtSuccessionCode liabilityAtSuccessionPlan
      .liabilityAtSuccession .liabilityAtSuccession liabilityAtSuccession_every_paragraph (.ca6829 (Merchants.closure true false))
  | .ca6829x5 => interpretationOf library liabilityAtSuccessionCode liabilityAtSuccessionPlan
      .liabilityAtSuccession .liabilityAtSuccession liabilityAtSuccession_every_paragraph (.ca6829x5 minorityShellDebt)
  | .ca6832 => interpretationOf library salesCollectionTermsCode salesCollectionTermsPlan
      .salesCollectionTerms .salesCollectionTerms salesCollectionTerms_every_paragraph (.ca6832 signedAfterBill)
  | .ca6833 => interpretationOf library salesCollectionTermsCode salesCollectionTermsPlan
      .salesCollectionTerms .salesCollectionTerms salesCollectionTerms_every_paragraph (.ca6833 ordinaryDemand)
  | .ca6834 => interpretationOf library salesCollectionTermsCode salesCollectionTermsPlan
      .salesCollectionTerms .salesCollectionTerms salesCollectionTerms_every_paragraph (.ca6834 ⟨⟨2025,3,10⟩,true,true,true,false⟩)
  | .ca6902x4 => interpretationOf library salesCollectionTermsCode salesCollectionTermsPlan
      .salesCollectionTerms .salesCollectionTerms salesCollectionTerms_every_paragraph (.ca6902x4 (interruptedPeriod "6902"))
  | .ca6964 => interpretationOf library salesCollectionTermsCode salesCollectionTermsPlan
      .salesCollectionTerms .salesCollectionTerms salesCollectionTerms_every_paragraph (.ca6964 (erroneousRefund "6961"))
  | .ca6933 => interpretationOf library refundNoticeWaiverCode refundNoticeWaiverPlan
      .refundNoticeWaiver .refundNoticeWaiver refundNoticeWaiver_every_paragraph (.ca6933 ⟨true,true,true,.board,[.articleAt 6901],false,⟨true,true,true,true⟩,⟨2025,4,1⟩,⟨2025,10,2⟩,some ⟨2025,10,1⟩,none,[1,2],[2],180000,100000,40000,true,false⟩)
  | .ca6902x2 => interpretationOf library salesRepaymentRemediesCode salesRepaymentRemediesPlan
      .salesRepaymentRemedies .salesRepaymentRemedies salesRepaymentRemedies_every_paragraph (.ca6902x2 propertyInLieu)
  | .ca6903 => interpretationOf library salesRepaymentRemediesCode salesRepaymentRemediesPlan
      .salesRepaymentRemedies .salesRepaymentRemedies salesRepaymentRemedies_every_paragraph (.ca6903 ⟨100000,90000,true,false⟩)
  | .ca6909 => interpretationOf library salesRepaymentRemediesCode salesRepaymentRemediesPlan
      .salesRepaymentRemedies .salesRepaymentRemedies salesRepaymentRemedies_every_paragraph (.ca6909 ⟨⟨2004,6,30⟩,30000,0,6300,50000,true,none,none,400000,36300⟩)
  | .ca6961 => interpretationOf library salesRepaymentRemediesCode salesRepaymentRemediesPlan
      .salesRepaymentRemedies .salesRepaymentRemedies salesRepaymentRemedies_every_paragraph (.ca6961 certifiedRefund)
  | .ca7153x6 => interpretationOf library salesRepaymentRemediesCode salesRepaymentRemediesPlan
      .salesRepaymentRemedies .salesRepaymentRemedies salesRepaymentRemedies_every_paragraph (.ca7153x6 (salesRecordEvidence 3))
  | .ca7155 => interpretationOf library salesRepaymentRemediesCode salesRepaymentRemediesPlan
      .salesRepaymentRemedies .salesRepaymentRemedies salesRepaymentRemedies_every_paragraph (.ca7155 (missingRetailLicense 300001))
  | .ca6902x8 => interpretationOf library mainStreetRetailElectionsCode mainStreetRetailElectionsPlan
      .mainStreetRetailElections .mainStreetRetailElections mainStreetRetailElections_every_paragraph (.ca6902x8 (shopReservation false))
  | .ca6902x10 => interpretationOf library mainStreetRetailElectionsCode mainStreetRetailElectionsPlan
      .mainStreetRetailElections .mainStreetRetailElections mainStreetRetailElections_every_paragraph (.ca6902x10 (shopReservation true))
  | .ca6902x7 => interpretationOf library mainStreetRetailElectionsCode mainStreetRetailElectionsPlan
      .mainStreetRetailElections .mainStreetRetailElections mainStreetRetailElections_every_paragraph (.ca6902x7 (lastHiringReturn false))
  | .ca6902x9 => interpretationOf library mainStreetRetailElectionsCode mainStreetRetailElectionsPlan
      .mainStreetRetailElections .mainStreetRetailElections mainStreetRetailElections_every_paragraph (.ca6902x9 (lastHiringReturn true))
  | .ca6902x5 => interpretationOf library studioRetailElectionCode studioRetailElectionPlan
      .studioRetailElection .studioRetailElection studioRetailElection_every_paragraph (.ca6902x5 studioGroupOffset)
  | .ca7102 => interpretationOf library stateSalesAccountsCode stateSalesAccountsPlan
      .stateSalesAccounts .stateSalesAccounts stateSalesAccounts_every_paragraph (.ca7102 treasuryQuarter)
  | .ca7102x1 => interpretationOf library stateSalesAccountsCode stateSalesAccountsPlan
      .stateSalesAccounts .stateSalesAccounts stateSalesAccounts_every_paragraph (.ca7102x1 dieselEstimate)
  | .ca7103 => interpretationOf library historicEventSalesCode historicEventSalesPlan
      .historicEventSales .historicEventSales historicEventSales_every_paragraph (.ca7103 stadiumDistribution)
  | .ca7104 => interpretationOf library motorReceiptDistributionCode motorReceiptDistributionPlan
      .motorReceiptDistribution .motorReceiptDistribution motorReceiptDistribution_every_paragraph (.ca7104 (roadQuarterExample false))
  | .ca7104x2 => interpretationOf library motorReceiptDistributionCode motorReceiptDistributionPlan
      .motorReceiptDistribution .motorReceiptDistribution motorReceiptDistribution_every_paragraph (.ca7104x2 (roadQuarterExample true))
  | .ca7104x3 => interpretationOf library motorReceiptDistributionCode motorReceiptDistributionPlan
      .motorReceiptDistribution .motorReceiptDistribution motorReceiptDistribution_every_paragraph (.ca7104x3 convertedBudget)
  | .ca7104x4 => interpretationOf library motorReceiptDistributionCode motorReceiptDistributionPlan
      .motorReceiptDistribution .motorReceiptDistribution motorReceiptDistribution_every_paragraph (.ca7104x4 (2500000,450000))
  | .ca7105x1 => interpretationOf library motorReceiptDistributionCode motorReceiptDistributionPlan
      .motorReceiptDistribution .motorReceiptDistribution motorReceiptDistribution_every_paragraph (.ca7105x1 (500000,60000))
  | .ca7105 => interpretationOf library motorReceiptDistributionCode motorReceiptDistributionPlan
      .motorReceiptDistribution .motorReceiptDistribution motorReceiptDistribution_every_paragraph (.ca7105 (historicalMotorBudget false))
  | .ca7106 => interpretationOf library motorReceiptDistributionCode motorReceiptDistributionPlan
      .motorReceiptDistribution .motorReceiptDistribution motorReceiptDistribution_every_paragraph (.ca7106 (historicalMotorBudget true))
  | .ca2801 => interpretationOf library countyPartitionOfParcelsCode countyPartitionOfParcelsPlan
      .countyPartitionOfParcels .countyPartitionOfParcels countyPartitionOfParcels_every_paragraph (.ca2801 dividedInterest)
  | .ca2802 => interpretationOf library countyPartitionOfParcelsCode countyPartitionOfParcelsPlan
      .countyPartitionOfParcels .countyPartitionOfParcels countyPartitionOfParcels_every_paragraph (.ca2802 dividedInterest)
  | .ca4131 => interpretationOf library countyPartitionOfParcelsCode countyPartitionOfParcelsPlan
      .countyPartitionOfParcels .countyPartitionOfParcels countyPartitionOfParcels_every_paragraph (.ca4131 dividedInterest)
  | .ca4132 => interpretationOf library countyPartitionOfParcelsCode countyPartitionOfParcelsPlan
      .countyPartitionOfParcels .countyPartitionOfParcels countyPartitionOfParcels_every_paragraph (.ca4132 dividedInterest)
  | .ca2821 => interpretationOf library countyPartitionOfParcelsCode countyPartitionOfParcelsPlan
      .countyPartitionOfParcels .countyPartitionOfParcels countyPartitionOfParcels_every_paragraph (.ca2821 MarchPartition)
  | .ca4151 => interpretationOf library countyPartitionOfParcelsCode countyPartitionOfParcelsPlan
      .countyPartitionOfParcels .countyPartitionOfParcels countyPartitionOfParcels_every_paragraph (.ca4151 MarchPartition)
  | .ca2823 => interpretationOf library countyPartitionOfParcelsCode countyPartitionOfParcelsPlan
      .countyPartitionOfParcels .countyPartitionOfParcels countyPartitionOfParcels_every_paragraph (.ca2823 countyPartition)
  | .ca4153 => interpretationOf library countyPartitionOfParcelsCode countyPartitionOfParcelsPlan
      .countyPartitionOfParcels .countyPartitionOfParcels countyPartitionOfParcels_every_paragraph (.ca4153 countyPartition)
  | .ca2811 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca2811 (parcelYearBill false true))
  | .ca2825 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca2825 (parcelYearBill true true))
  | .ca2826 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca2826 (parcelYearBill false true))
  | .ca4141 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca4141 (parcelYearBill false false))
  | .ca4154 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca4154 (parcelYearBill true false))
  | .ca4155 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca4155 (parcelYearBill false false))
  | .ca4156 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca4156 (parcelYearBill false false))
  | .ca4157 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca4157 (parcelYearBill false false))
  | .ca4102 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca4102 (parcelYearBill true false))
  | .ca4103 => interpretationOf library parcelLevyAndRedemptionCode parcelLevyAndRedemptionPlan
      .parcelLevyAndRedemption .parcelLevyAndRedemption parcelLevyAndRedemption_every_paragraph (.ca4103 (parcelYearBill true false))
  | .ca3704x7 => interpretationOf library contactAndCorrectionCode contactAndCorrectionPlan
      .contactAndCorrection .contactAndCorrection contactAndCorrection_every_paragraph (.ca3704x7 occupantSale)
  | .ca4112 => interpretationOf library contactAndCorrectionCode contactAndCorrectionPlan
      .contactAndCorrection .contactAndCorrection contactAndCorrection_every_paragraph (.ca4112 occupantSale)
  | .ca4114 => interpretationOf library contactAndCorrectionCode contactAndCorrectionPlan
      .contactAndCorrection .contactAndCorrection contactAndCorrection_every_paragraph (.ca4114 collectorError)
  | .ca4115 => interpretationOf library contactAndCorrectionCode contactAndCorrectionPlan
      .contactAndCorrection .contactAndCorrection contactAndCorrection_every_paragraph (.ca4115 collectorError)
  | .ca4143 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4143 ⟨55000,5000,80000,true,true,true,true,500,800,600,true⟩)
  | .ca4186 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4186 parcelFollowUp)
  | .ca4216 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4216 parcelFollowUp)
  | .ca4217 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4217 parcelFollowUp)
  | .ca4218 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4218 parcelFollowUp)
  | .ca4220 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4220 parcelFollowUp)
  | .ca4221 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4221 parcelFollowUp)
  | .ca4225 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4225 parcelFollowUp)
  | .ca4222x5 => interpretationOf library planForParcelRedemptionCode planForParcelRedemptionPlan
      .planForParcelRedemption .planForParcelRedemption planForParcelRedemption_every_paragraph (.ca4222x5 ⟨⟨2026,3,1⟩,{(OwnerRedemption.requestDeferred 2026 false) with collectorGranted := true, assessedInterestCents := 320},⟨2026,4,10⟩,100000⟩)
  | .ca2781x5 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca2781x5 ⟨true,true,true,true,true,550000,false⟩)
  | .ca2852 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca2852 alternativeAssessment)
  | .ca2855 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca2855 alternativeAssessment)
  | .ca4377 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca4377 alternativeAssessment)
  | .ca4104 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca4104 partitionCertificate)
  | .ca4105x2 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca4105x2 partitionCertificate)
  | .ca4106 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca4106 partitionCertificate)
  | .ca4109 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca4109 partitionCertificate)
  | .ca4109x5 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca4109x5 partitionCertificate)
  | .ca4108 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca4108 lastCountyAccount)
  | .ca4108x5 => interpretationOf library propertyPaymentRecordsCode propertyPaymentRecordsPlan
      .propertyPaymentRecords .propertyPaymentRecords propertyPaymentRecords_every_paragraph (.ca4108x5 lastCountyAccount)
  | .ca3691 => interpretationOf library parcelSalePowerCode parcelSalePowerPlan
      .parcelSalePower .parcelSalePower parcelSalePower_every_paragraph (.ca3691 acceleratedParcel)
  | .ca3691x1 => interpretationOf library parcelSalePowerCode parcelSalePowerPlan
      .parcelSalePower .parcelSalePower parcelSalePower_every_paragraph (.ca3691x1 acceleratedParcel)
  | .ca3691x2 => interpretationOf library parcelSalePowerCode parcelSalePowerPlan
      .parcelSalePower .parcelSalePower parcelSalePower_every_paragraph (.ca3691x2 acceleratedParcel)
  | .ca3692x4 => interpretationOf library parcelSalePowerCode parcelSalePowerPlan
      .parcelSalePower .parcelSalePower parcelSalePower_every_paragraph (.ca3692x4 lowIncomeAuction)
  | .ca3772x5 => interpretationOf library parcelSalePowerCode parcelSalePowerPlan
      .parcelSalePower .parcelSalePower parcelSalePower_every_paragraph (.ca3772x5 lowIncomeAuction)
  | .ca3351 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3351 (publishedDefault false))
  | .ca3352 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3352 (publishedDefault false))
  | .ca3371 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3371 (publishedDefault false))
  | .ca3372 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3372 (publishedDefault false))
  | .ca3361 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3361 (publishedDefault true))
  | .ca3362 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3362 (publishedDefault true))
  | .ca3363 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3363 publishedAuction)
  | .ca3373 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3373 publishedAuction)
  | .ca3381 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3381 publishedAuction)
  | .ca3382 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3382 publishedAuction)
  | .ca3385 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3385 publishedAuction)
  | .ca3702 => interpretationOf library publicationOfDefaultsCode publicationOfDefaultsPlan
      .publicationOfDefaults .publicationOfDefaults publicationOfDefaults_every_paragraph (.ca3702 publishedAuction)
  | .ca3365 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3365 (parcelAddressee true))
  | .ca3701 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3701 (parcelAddressee false))
  | .ca3704 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3704 (parcelAddressee false))
  | .ca3799 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3799 (parcelAddressee false))
  | .ca3375 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3375 deferredLienParcel)
  | .ca3376 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3376 deferredLienParcel)
  | .ca3452 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3452 missingBid)
  | .ca3456 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3456 missingBid)
  | .ca3441 => interpretationOf library mailedAuctionConditionsCode mailedAuctionConditionsPlan
      .mailedAuctionConditions .mailedAuctionConditions mailedAuctionConditions_every_paragraph (.ca3441 ⟨true,true,65000,10000,true⟩)

def catalog : List Code := [
  .ca7056x6, .ca7094, .ca7094x1, .ca7096, .ca7099,
  .ca7099x1, .ca6593x5, .ca6596, .ca6597, .ca7060,
  .ca6814, .ca6829, .ca6829x5, .ca6832, .ca6833,
  .ca6834, .ca6902x4, .ca6964, .ca6933, .ca6902x2,
  .ca6903, .ca6909, .ca6961, .ca7153x6, .ca7155,
  .ca6902x8, .ca6902x10, .ca6902x7, .ca6902x9, .ca6902x5,
  .ca7102, .ca7102x1, .ca7103, .ca7104, .ca7104x2,
  .ca7104x3, .ca7104x4, .ca7105x1, .ca7105, .ca7106,
  .ca2801, .ca2802, .ca4131, .ca4132, .ca2821,
  .ca4151, .ca2823, .ca4153, .ca2811, .ca2825,
  .ca2826, .ca4141, .ca4154, .ca4155, .ca4156,
  .ca4157, .ca4102, .ca4103, .ca3704x7, .ca4112,
  .ca4114, .ca4115, .ca4143, .ca4186, .ca4216,
  .ca4217, .ca4218, .ca4220, .ca4221, .ca4225,
  .ca4222x5, .ca2781x5, .ca2852, .ca2855, .ca4377,
  .ca4104, .ca4105x2, .ca4106, .ca4109, .ca4109x5,
  .ca4108, .ca4108x5, .ca3691, .ca3691x1, .ca3691x2,
  .ca3692x4, .ca3772x5, .ca3351, .ca3352, .ca3371,
  .ca3372, .ca3361, .ca3362, .ca3363, .ca3373,
  .ca3381, .ca3382, .ca3385, .ca3702, .ca3365,
  .ca3701, .ca3704, .ca3799, .ca3375, .ca3376,
  .ca3452, .ca3456, .ca3441]
end TaxLaw.StateProcedureRetailActRemediesLaw

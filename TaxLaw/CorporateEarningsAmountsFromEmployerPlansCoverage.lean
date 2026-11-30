import TaxLaw.CorporateEarningsAmountsFromEmployerPlansRules
namespace TaxLaw.CorporateEarningsAmountsFromEmployerPlansLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def amountsFromEmployerPlansCode : TrustAndContractDistributionsQuery → Code
  | .code402 .. => .code402
  | .code402A .. => .code402A
  | .code403 .. => .code403

theorem amountsFromEmployerPlans_every_paragraph (x : TrustAndContractDistributionsQuery) :
    coveredRows (amountsFromEmployerPlansPlan x) (amountsFromEmployerPlansCode x).words ∧
    consequence ⟨amountsFromEmployerPlansCode x,some true,.amountsFromEmployerPlans x⟩ = .effect (.amountsFromEmployerPlans (decidePlan (amountsFromEmployerPlansPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pensionEmployerTermsCode : AggregationOfPlanBenefitsQuery → Code
  | .code414 .. => .code414

theorem pensionEmployerTerms_every_paragraph (x : AggregationOfPlanBenefitsQuery) :
    coveredRows (pensionEmployerTermsPlan x) (pensionEmployerTermsCode x).words ∧
    consequence ⟨pensionEmployerTermsCode x,some true,.pensionEmployerTerms x⟩ = .effect (.pensionEmployerTerms (decidePlan (pensionEmployerTermsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employeeTrustQualificationCode : QualifiedEmployeeTrustQuery → Code
  | .code401 .. => .code401

theorem employeeTrustQualification_every_paragraph (x : QualifiedEmployeeTrustQuery) :
    coveredRows (employeeTrustQualificationPlan x) (employeeTrustQualificationCode x).words ∧
    consequence ⟨employeeTrustQualificationCode x,some true,.employeeTrustQualification x⟩ = .effect (.employeeTrustQualification (decidePlan (employeeTrustQualificationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def bookMethodsAndChangesCode : YearAndReceiptChoiceQuery → Code
  | .code444 .. => .code444
  | .code446 .. => .code446
  | .code447 .. => .code447
  | .code448 .. => .code448
  | .code464 .. => .code464
  | .code481 .. => .code481

theorem bookMethodsAndChanges_every_paragraph (x : YearAndReceiptChoiceQuery) :
    coveredRows (bookMethodsAndChangesPlan x) (bookMethodsAndChangesCode x).words ∧
    consequence ⟨bookMethodsAndChangesCode x,some true,.bookMethodsAndChanges x⟩ = .effect (.bookMethodsAndChanges (decidePlan (bookMethodsAndChangesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeFromInstalmentSalesCode : InstallmentsAndNoteTransfersQuery → Code
  | .code453 .. => .code453
  | .code453A .. => .code453A
  | .code453B .. => .code453B
  | .code483 .. => .code483

theorem incomeFromInstalmentSales_every_paragraph (x : InstallmentsAndNoteTransfersQuery) :
    coveredRows (incomeFromInstalmentSalesPlan x) (incomeFromInstalmentSalesCode x).words ∧
    consequence ⟨incomeFromInstalmentSalesCode x,some true,.incomeFromInstalmentSales x⟩ = .effect (.incomeFromInstalmentSales (decidePlan (incomeFromInstalmentSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualReceiptAndPrepaymentsCode : EarnedAndPrepaidIncomeQuery → Code
  | .code451 .. => .code451
  | .code454 .. => .code454
  | .code455 .. => .code455
  | .code456 .. => .code456
  | .code458 .. => .code458

theorem annualReceiptAndPrepayments_every_paragraph (x : EarnedAndPrepaidIncomeQuery) :
    coveredRows (annualReceiptAndPrepaymentsPlan x) (annualReceiptAndPrepaymentsCode x).words ∧
    consequence ⟨annualReceiptAndPrepaymentsCode x,some true,.annualReceiptAndPrepayments x⟩ = .effect (.annualReceiptAndPrepayments (decidePlan (annualReceiptAndPrepaymentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeOnLongContractsCode : ProgressInConstructionQuery → Code
  | .code460 .. => .code460

theorem incomeOnLongContracts_every_paragraph (x : ProgressInConstructionQuery) :
    coveredRows (incomeOnLongContractsPlan x) (incomeOnLongContractsCode x).words ∧
    consequence ⟨incomeOnLongContractsCode x,some true,.incomeOnLongContracts x⟩ = .effect (.incomeOnLongContracts (decidePlan (incomeOnLongContractsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def postRiskLossOrdersCode : OrderedBusinessLossQuery → Code
  | .code461 .. => .code461
  | .code465 .. => .code465
  | .code469 .. => .code469

theorem postRiskLossOrders_every_paragraph (x : OrderedBusinessLossQuery) :
    coveredRows (postRiskLossOrdersPlan x) (postRiskLossOrdersCode x).words ∧
    consequence ⟨postRiskLossOrdersCode x,some true,.postRiskLossOrders x⟩ = .effect (.postRiskLossOrders (decidePlan (postRiskLossOrdersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxesOnElectedFundsCode : ReservesUponElectionQuery → Code
  | .code468 .. => .code468
  | .code468A .. => .code468A
  | .code468B .. => .code468B

theorem taxesOnElectedFunds_every_paragraph (x : ReservesUponElectionQuery) :
    coveredRows (taxesOnElectedFundsPlan x) (taxesOnElectedFundsCode x).words ∧
    consequence ⟨taxesOnElectedFundsCode x,some true,.taxesOnElectedFunds x⟩ = .effect (.taxesOnElectedFunds (decidePlan (taxesOnElectedFundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def marketValuesByPeriodCode : DealerAssetYearQuery → Code
  | .code475 .. => .code475

theorem marketValuesByPeriod_every_paragraph (x : DealerAssetYearQuery) :
    coveredRows (marketValuesByPeriodPlan x) (marketValuesByPeriodCode x).words ∧
    consequence ⟨marketValuesByPeriodCode x,some true,.marketValuesByPeriod x⟩ = .effect (.marketValuesByPeriod (decidePlan (marketValuesByPeriodPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def allocatingToPartnersCode : PartnersInBusinessQuery → Code
  | .code702 .. => .code702
  | .code703 .. => .code703
  | .code704 .. => .code704
  | .code705 .. => .code705
  | .code706 .. => .code706
  | .code707 .. => .code707
  | .code709 .. => .code709
  | .code761 .. => .code761

theorem allocatingToPartners_every_paragraph (x : PartnersInBusinessQuery) :
    coveredRows (allocatingToPartnersPlan x) (allocatingToPartnersCode x).words ∧
    consequence ⟨allocatingToPartnersCode x,some true,.allocatingToPartners x⟩ = .effect (.allocatingToPartners (decidePlan (allocatingToPartnersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def partnerPropertyTransfersCode : PartnershipEntrantsQuery → Code
  | .code721 .. => .code721
  | .code724 .. => .code724
  | .code731 .. => .code731
  | .code732 .. => .code732
  | .code733 .. => .code733
  | .code734 .. => .code734
  | .code735 .. => .code735
  | .code736 .. => .code736
  | .code737 .. => .code737
  | .code743 .. => .code743
  | .code751 .. => .code751
  | .code752 .. => .code752
  | .code755 .. => .code755

theorem partnerPropertyTransfers_every_paragraph (x : PartnershipEntrantsQuery) :
    coveredRows (partnerPropertyTransfersPlan x) (partnerPropertyTransfersCode x).words ∧
    consequence ⟨partnerPropertyTransfersCode x,some true,.partnerPropertyTransfers x⟩ = .effect (.partnerPropertyTransfers (decidePlan (partnerPropertyTransfersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def regimeForInvestmentFundsCode : InvestmentDividendYearsQuery → Code
  | .code851 .. => .code851
  | .code853 .. => .code853
  | .code853A .. => .code853A
  | .code854 .. => .code854
  | .code855 .. => .code855
  | .code858 .. => .code858
  | .code859 .. => .code859
  | .code860 .. => .code860

theorem regimeForInvestmentFunds_every_paragraph (x : InvestmentDividendYearsQuery) :
    coveredRows (regimeForInvestmentFundsPlan x) (regimeForInvestmentFundsCode x).words ∧
    consequence ⟨regimeForInvestmentFundsCode x,some true,.regimeForInvestmentFunds x⟩ = .effect (.regimeForInvestmentFunds (decidePlan (regimeForInvestmentFundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fundTaxAndReportsCode : FundShareTaxPeriodsQuery → Code
  | .code852 .. => .code852

theorem fundTaxAndReports_every_paragraph (x : FundShareTaxPeriodsQuery) :
    coveredRows (fundTaxAndReportsPlan x) (fundTaxAndReportsCode x).words ∧
    consequence ⟨fundTaxAndReportsCode x,some true,.fundTaxAndReports x⟩ = .effect (.fundTaxAndReports (decidePlan (fundTaxAndReportsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mortgageInterestsAndLeviesCode : MortgageInstrumentsQuery → Code
  | .code860A .. => .code860A
  | .code860B .. => .code860B
  | .code860C .. => .code860C
  | .code860D .. => .code860D
  | .code860E .. => .code860E
  | .code860F .. => .code860F
  | .code860G .. => .code860G

theorem mortgageInterestsAndLevies_every_paragraph (x : MortgageInstrumentsQuery) :
    coveredRows (mortgageInterestsAndLeviesPlan x) (mortgageInterestsAndLeviesCode x).words ∧
    consequence ⟨mortgageInterestsAndLeviesCode x,some true,.mortgageInterestsAndLevies x⟩ = .effect (.mortgageInterestsAndLevies (decidePlan (mortgageInterestsAndLeviesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def realtyEligibilityYearCode : REITAssetRequirementsQuery → Code
  | .code856 .. => .code856

theorem realtyEligibilityYear_every_paragraph (x : REITAssetRequirementsQuery) :
    coveredRows (realtyEligibilityYearPlan x) (realtyEligibilityYearCode x).words ∧
    consequence ⟨realtyEligibilityYearCode x,some true,.realtyEligibilityYear x⟩ = .effect (.realtyEligibilityYear (decidePlan (realtyEligibilityYearPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def trustIncomeRecordsCode : CurrentREITIncomeQuery → Code
  | .code857 .. => .code857

theorem trustIncomeRecords_every_paragraph (x : CurrentREITIncomeQuery) :
    coveredRows (trustIncomeRecordsPlan x) (trustIncomeRecordsCode x).words ∧
    consequence ⟨trustIncomeRecordsCode x,some true,.trustIncomeRecords x⟩ = .effect (.trustIncomeRecords (decidePlan (trustIncomeRecordsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def californiaLienValuationCode : ParcelAppraisalBasesQuery → Code
  | .tax51 .. => .tax51
  | .tax51z5 .. => .tax51z5
  | .tax52 .. => .tax52
  | .tax53 .. => .tax53
  | .tax80 .. => .tax80
  | .tax93 .. => .tax93

theorem californiaLienValuation_every_paragraph (x : ParcelAppraisalBasesQuery) :
    coveredRows (californiaLienValuationPlan x) (californiaLienValuationCode x).words ∧
    consequence ⟨californiaLienValuationCode x,some true,.californiaLienValuation x⟩ = .effect (.californiaLienValuation (decidePlan (californiaLienValuationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ownersEntitiesAndLeasesCode : TransferAndResetQuery → Code
  | .tax61 .. => .tax61
  | .tax62 .. => .tax62
  | .tax63 .. => .tax63
  | .tax64 .. => .tax64
  | .tax64z1 .. => .tax64z1
  | .tax65 .. => .tax65
  | .tax65z1 .. => .tax65z1
  | .tax66 .. => .tax66

theorem ownersEntitiesAndLeases_every_paragraph (x : TransferAndResetQuery) :
    coveredRows (ownersEntitiesAndLeasesPlan x) (ownersEntitiesAndLeasesCode x).words ∧
    consequence ⟨ownersEntitiesAndLeasesCode x,some true,.ownersEntitiesAndLeases x⟩ = .effect (.ownersEntitiesAndLeases (decidePlan (ownersEntitiesAndLeasesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def parksAndCoresidentsCode : ParkDeedAndJointQuery → Code
  | .tax62z1 .. => .tax62z1
  | .tax62z2 .. => .tax62z2
  | .tax62z3 .. => .tax62z3
  | .tax62z5 .. => .tax62z5

theorem parksAndCoresidents_every_paragraph (x : ParkDeedAndJointQuery) :
    coveredRows (parksAndCoresidentsPlan x) (parksAndCoresidentsCode x).words ∧
    consequence ⟨parksAndCoresidentsCode x,some true,.parksAndCoresidents x⟩ = .effect (.parksAndCoresidents (decidePlan (parksAndCoresidentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def familyPropertyTransferDateCode : DatesAndHomeClaimsQuery → Code
  | .tax63z1 .. => .tax63z1
  | .tax63z2 .. => .tax63z2
  | .tax63z2y2021 .. => .tax63z2y2021

theorem familyPropertyTransferDate_every_paragraph (x : DatesAndHomeClaimsQuery) :
    coveredRows (familyPropertyTransferDatePlan x) (familyPropertyTransferDateCode x).words ∧
    consequence ⟨familyPropertyTransferDateCode x,some true,.familyPropertyTransferDate x⟩ = .effect (.familyPropertyTransferDate (decidePlan (familyPropertyTransferDatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def substituteRealtyAfterLossCode : MoveOrRebuildQuery → Code
  | .tax68 .. => .tax68
  | .tax69 .. => .tax69
  | .tax69z3 .. => .tax69z3
  | .tax69z4 .. => .tax69z4
  | .tax70z5 .. => .tax70z5

theorem substituteRealtyAfterLoss_every_paragraph (x : MoveOrRebuildQuery) :
    coveredRows (substituteRealtyAfterLossPlan x) (substituteRealtyAfterLossCode x).words ∧
    consequence ⟨substituteRealtyAfterLossCode x,some true,.substituteRealtyAfterLoss x⟩ = .effect (.substituteRealtyAfterLoss (decidePlan (substituteRealtyAfterLossPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def baseTransferToResidenceCode : SaleOrMoveDateQuery → Code
  | .tax69z5 .. => .tax69z5
  | .tax69z6 .. => .tax69z6

theorem baseTransferToResidence_every_paragraph (x : SaleOrMoveDateQuery) :
    coveredRows (baseTransferToResidencePlan x) (baseTransferToResidenceCode x).words ∧
    consequence ⟨baseTransferToResidenceCode x,some true,.baseTransferToResidence x⟩ = .effect (.baseTransferToResidence (decidePlan (baseTransferToResidencePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def excludeNewConstructionCode : InstallationAndRetrofitQuery → Code
  | .tax70 .. => .tax70
  | .tax72 .. => .tax72
  | .tax73 .. => .tax73
  | .tax74 .. => .tax74
  | .tax74z3 .. => .tax74z3
  | .tax74z5 .. => .tax74z5
  | .tax74z6 .. => .tax74z6
  | .tax74z7 .. => .tax74z7
  | .tax74z8 .. => .tax74z8

theorem excludeNewConstruction_every_paragraph (x : InstallationAndRetrofitQuery) :
    coveredRows (excludeNewConstructionPlan x) (excludeNewConstructionCode x).words ∧
    consequence ⟨excludeNewConstructionCode x,some true,.excludeNewConstruction x⟩ = .effect (.excludeNewConstruction (decidePlan (excludeNewConstructionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def supplementalValuesByRollCode : AdditionalValueAndTaxQuery → Code
  | .tax75 .. => .tax75
  | .tax75z1 .. => .tax75z1
  | .tax75z5 .. => .tax75z5
  | .tax75z10 .. => .tax75z10
  | .tax75z11 .. => .tax75z11
  | .tax75z12 .. => .tax75z12
  | .tax75z15 .. => .tax75z15
  | .tax75z40 .. => .tax75z40
  | .tax75z41 .. => .tax75z41

theorem supplementalValuesByRoll_every_paragraph (x : AdditionalValueAndTaxQuery) :
    coveredRows (supplementalValuesByRollPlan x) (supplementalValuesByRollCode x).words ∧
    consequence ⟨supplementalValuesByRollCode x,some true,.supplementalValuesByRoll x⟩ = .effect (.supplementalValuesByRoll (decidePlan (supplementalValuesByRollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def supplementExemptionAndAppealCode : SupplementTaxReliefQuery → Code
  | .suppClaim .. => .suppClaim
  | .beforeSchoolClaim .. => .beforeSchoolClaim
  | .extendedUseTest .. => .extendedUseTest
  | .explainSupplement .. => .explainSupplement
  | .negativeClaim .. => .negativeClaim

theorem supplementExemptionAndAppeal_every_paragraph (x : SupplementTaxReliefQuery) :
    coveredRows (supplementExemptionAndAppealPlan x) (supplementExemptionAndAppealCode x).words ∧
    consequence ⟨supplementExemptionAndAppealCode x,some true,.supplementExemptionAndAppeal x⟩ = .effect (.supplementExemptionAndAppeal (decidePlan (supplementExemptionAndAppealPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .code402 => interpretationOf library amountsFromEmployerPlansCode amountsFromEmployerPlansPlan
      .amountsFromEmployerPlans .amountsFromEmployerPlans amountsFromEmployerPlans_every_paragraph (.code402 deferredHospitalPayments)
  | .code402A => interpretationOf library amountsFromEmployerPlansCode amountsFromEmployerPlansPlan
      .amountsFromEmployerPlans .amountsFromEmployerPlans amountsFromEmployerPlans_every_paragraph (.code402A (designatedFirstHouse true))
  | .code403 => interpretationOf library amountsFromEmployerPlansCode amountsFromEmployerPlansPlan
      .amountsFromEmployerPlans .amountsFromEmployerPlans amountsFromEmployerPlans_every_paragraph (.code403 (citySchoolDeferrals 50))
  | .code414 => interpretationOf library pensionEmployerTermsCode pensionEmployerTermsPlan
      .pensionEmployerTerms .pensionEmployerTerms pensionEmployerTerms_every_paragraph (.code414 serviceAndEnrollmentReturn)
  | .code401 => interpretationOf library employeeTrustQualificationCode employeeTrustQualificationPlan
      .employeeTrustQualification .employeeTrustQualification employeeTrustQualification_every_paragraph (.code401 (pensionAndSalaryElection false))
  | .code444 => interpretationOf library bookMethodsAndChangesCode bookMethodsAndChangesPlan
      .bookMethodsAndChanges .bookMethodsAndChanges bookMethodsAndChanges_every_paragraph (.code444 (TaxLaw.Accounts.depositCase true))
  | .code446 => interpretationOf library bookMethodsAndChangesCode bookMethodsAndChangesPlan
      .bookMethodsAndChanges .bookMethodsAndChanges bookMethodsAndChanges_every_paragraph (.code446 (TaxLaw.EntityIncomeLaw.movingToAccrual true))
  | .code447 => interpretationOf library bookMethodsAndChangesCode bookMethodsAndChangesPlan
      .bookMethodsAndChanges .bookMethodsAndChanges bookMethodsAndChanges_every_paragraph (.code447 (farmingBooks 1))
  | .code448 => interpretationOf library bookMethodsAndChangesCode bookMethodsAndChangesPlan
      .bookMethodsAndChanges .bookMethodsAndChanges bookMethodsAndChanges_every_paragraph (.code448 (accountingFirm 9500))
  | .code464 => interpretationOf library bookMethodsAndChangesCode bookMethodsAndChangesPlan
      .bookMethodsAndChanges .bookMethodsAndChanges bookMethodsAndChanges_every_paragraph (.code464 (buysSpringInputs 150000))
  | .code481 => interpretationOf library bookMethodsAndChangesCode bookMethodsAndChangesPlan
      .bookMethodsAndChanges .bookMethodsAndChanges bookMethodsAndChanges_every_paragraph (.code481 (corporationChangesBooks 21))
  | .code453 => interpretationOf library incomeFromInstalmentSalesCode incomeFromInstalmentSalesPlan
      .incomeFromInstalmentSales .incomeFromInstalmentSales incomeFromInstalmentSales_every_paragraph (.code453 (pledgeAfterSale 60000))
  | .code453A => interpretationOf library incomeFromInstalmentSalesCode incomeFromInstalmentSalesPlan
      .incomeFromInstalmentSales .incomeFromInstalmentSales incomeFromInstalmentSales_every_paragraph (.code453A (corporationSellsLand 10000000))
  | .code453B => interpretationOf library incomeFromInstalmentSalesCode incomeFromInstalmentSalesPlan
      .incomeFromInstalmentSales .incomeFromInstalmentSales incomeFromInstalmentSales_every_paragraph (.code453B (relatedCancellation true))
  | .code483 => interpretationOf library incomeFromInstalmentSalesCode incomeFromInstalmentSalesPlan
      .incomeFromInstalmentSales .incomeFromInstalmentSales incomeFromInstalmentSales_every_paragraph (.code483 (farmToDaughter false))
  | .code451 => interpretationOf library annualReceiptAndPrepaymentsCode annualReceiptAndPrepaymentsPlan
      .annualReceiptAndPrepayments .annualReceiptAndPrepayments annualReceiptAndPrepayments_every_paragraph (.code451 (cardAndMembershipRevenue false))
  | .code454 => interpretationOf library annualReceiptAndPrepaymentsCode annualReceiptAndPrepaymentsPlan
      .annualReceiptAndPrepayments .annualReceiptAndPrepayments annualReceiptAndPrepayments_every_paragraph (.code454 redeemOldDiscount)
  | .code455 => interpretationOf library annualReceiptAndPrepaymentsCode annualReceiptAndPrepaymentsPlan
      .annualReceiptAndPrepayments .annualReceiptAndPrepayments annualReceiptAndPrepayments_every_paragraph (.code455 (TaxLaw.EntityIncomeLaw.subscriptionExit 10,false))
  | .code456 => interpretationOf library annualReceiptAndPrepaymentsCode annualReceiptAndPrepaymentsPlan
      .annualReceiptAndPrepayments .annualReceiptAndPrepayments annualReceiptAndPrepayments_every_paragraph (.code456 (membershipRenewal 36))
  | .code458 => interpretationOf library annualReceiptAndPrepaymentsCode annualReceiptAndPrepaymentsPlan
      .annualReceiptAndPrepayments .annualReceiptAndPrepayments annualReceiptAndPrepayments_every_paragraph (.code458 (newPublisher true))
  | .code460 => interpretationOf library incomeOnLongContractsCode incomeOnLongContractsPlan
      .incomeOnLongContracts .incomeOnLongContracts incomeOnLongContracts_every_paragraph (.code460 (apartmentsBegun false))
  | .code461 => interpretationOf library postRiskLossOrdersCode postRiskLossOrdersPlan
      .postRiskLossOrders .postRiskLossOrders postRiskLossOrders_every_paragraph (.code461 returnAfterAmendedExpense)
  | .code465 => interpretationOf library postRiskLossOrdersCode postRiskLossOrdersPlan
      .postRiskLossOrders .postRiskLossOrders postRiskLossOrders_every_paragraph (.code465 (staffThresholdLoss 15000))
  | .code469 => interpretationOf library postRiskLossOrdersCode postRiskLossOrdersPlan
      .postRiskLossOrders .postRiskLossOrders postRiskLossOrders_every_paragraph (.code469 lettingWithPriorLoss)
  | .code468 => interpretationOf library taxesOnElectedFundsCode taxesOnElectedFundsPlan
      .taxesOnElectedFunds .taxesOnElectedFunds taxesOnElectedFunds_every_paragraph (.code468 mineClosesLater)
  | .code468A => interpretationOf library taxesOnElectedFundsCode taxesOnElectedFundsPlan
      .taxesOnElectedFunds .taxesOnElectedFunds taxesOnElectedFunds_every_paragraph (.code468A laterPlantTransfer)
  | .code468B => interpretationOf library taxesOnElectedFundsCode taxesOnElectedFundsPlan
      .taxesOnElectedFunds .taxesOnElectedFunds taxesOnElectedFunds_every_paragraph (.code468B designatedCourtEscrow)
  | .code475 => interpretationOf library marketValuesByPeriodCode marketValuesByPeriodPlan
      .marketValuesByPeriod .marketValuesByPeriod marketValuesByPeriod_every_paragraph (.code475 misidentifiedShare)
  | .code702 => interpretationOf library allocatingToPartnersCode allocatingToPartnersPlan
      .allocatingToPartners .allocatingToPartners allocatingToPartners_every_paragraph (.code702 allocatedLoss702)
  | .code703 => interpretationOf library allocatingToPartnersCode allocatingToPartnersPlan
      .allocatingToPartners .allocatingToPartners allocatingToPartners_every_paragraph (.code703 allocatedLoss702)
  | .code704 => interpretationOf library allocatingToPartnersCode allocatingToPartnersPlan
      .allocatingToPartners .allocatingToPartners allocatingToPartners_every_paragraph (.code704 (mismatchedContributions 180))
  | .code705 => interpretationOf library allocatingToPartnersCode allocatingToPartnersPlan
      .allocatingToPartners .allocatingToPartners allocatingToPartners_every_paragraph (.code705 TaxLaw.MembersLaw.contributionBasis)
  | .code706 => interpretationOf library allocatingToPartnersCode allocatingToPartnersPlan
      .allocatingToPartners .allocatingToPartners allocatingToPartners_every_paragraph (.code706 memberDeparts)
  | .code707 => interpretationOf library allocatingToPartnersCode allocatingToPartnersPlan
      .allocatingToPartners .allocatingToPartners allocatingToPartners_every_paragraph (.code707 (disguisedServiceFee 5))
  | .code709 => interpretationOf library allocatingToPartnersCode allocatingToPartnersPlan
      .allocatingToPartners .allocatingToPartners allocatingToPartners_every_paragraph (.code709 (TaxLaw.MembersLaw.firstCosts false))
  | .code761 => interpretationOf library allocatingToPartnersCode allocatingToPartnersPlan
      .allocatingToPartners .allocatingToPartners allocatingToPartners_every_paragraph (.code761 coupleOperatesBusiness)
  | .code721 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code721 mortgageEntry)
  | .code724 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code724 TaxLaw.PropertyPartnerLaw.builtIn)
  | .code731 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code731 (mixedDistribution false))
  | .code732 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code732 twoClassesDelivered)
  | .code733 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code733 unquotedExit)
  | .code734 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code734 (TaxLaw.FirmPartner.expensive 1))
  | .code735 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code735 (TaxLaw.PropertyPartnerLaw.anniversary 0))
  | .code736 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code736 (TaxLaw.PropertyPartnerLaw.survivor 28000))
  | .code737 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code737 retainedGainAndLoss)
  | .code743 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code743 (TaxLaw.FirmPartner.sameNet 1))
  | .code751 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code751 (inventoryAboveTest 1))
  | .code752 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code752 mortgageEntry)
  | .code755 => interpretationOf library partnerPropertyTransfersCode partnerPropertyTransfersPlan
      .partnerPropertyTransfers .partnerPropertyTransfers partnerPropertyTransfers_every_paragraph (.code755 barredCostReduction)
  | .code851 => interpretationOf library regimeForInvestmentFundsCode regimeForInvestmentFundsPlan
      .regimeForInvestmentFunds .regimeForInvestmentFunds regimeForInvestmentFunds_every_paragraph (.code851 (secondQuarterFailure 31))
  | .code853 => interpretationOf library regimeForInvestmentFundsCode regimeForInvestmentFundsPlan
      .regimeForInvestmentFunds .regimeForInvestmentFunds regimeForInvestmentFunds_every_paragraph (.code853 (passEligibleTaxes 501))
  | .code853A => interpretationOf library regimeForInvestmentFundsCode regimeForInvestmentFundsPlan
      .regimeForInvestmentFunds .regimeForInvestmentFunds regimeForInvestmentFunds_every_paragraph (.code853A bondStillEligible)
  | .code854 => interpretationOf library regimeForInvestmentFundsCode regimeForInvestmentFundsPlan
      .regimeForInvestmentFunds .regimeForInvestmentFunds regimeForInvestmentFunds_every_paragraph (.code854 (qualifiedFundDistribution 1999))
  | .code855 => interpretationOf library regimeForInvestmentFundsCode regimeForInvestmentFundsPlan
      .regimeForInvestmentFunds .regimeForInvestmentFunds regimeForInvestmentFunds_every_paragraph (.code855 (TaxLaw.Funds.later 15))
  | .code858 => interpretationOf library regimeForInvestmentFundsCode regimeForInvestmentFundsPlan
      .regimeForInvestmentFunds .regimeForInvestmentFunds regimeForInvestmentFunds_every_paragraph (.code858 (TaxLaw.Funds.later 15))
  | .code859 => interpretationOf library regimeForInvestmentFundsCode regimeForInvestmentFundsPlan
      .regimeForInvestmentFunds .regimeForInvestmentFunds regimeForInvestmentFunds_every_paragraph (.code859 calendarSwitch)
  | .code860 => interpretationOf library regimeForInvestmentFundsCode regimeForInvestmentFundsPlan
      .regimeForInvestmentFunds .regimeForInvestmentFunds regimeForInvestmentFunds_every_paragraph (.code860 (fundDelinquency 90))
  | .code852 => interpretationOf library fundTaxAndReportsCode fundTaxAndReportsPlan
      .fundTaxAndReports .fundTaxAndReports fundTaxAndReports_every_paragraph (.code852 (paidNetInterest 90000))
  | .code860A => interpretationOf library mortgageInterestsAndLeviesCode mortgageInterestsAndLeviesPlan
      .mortgageInterestsAndLevies .mortgageInterestsAndLevies mortgageInterestsAndLevies_every_paragraph (.code860A (TaxLaw.EntityIncomeLaw.endsAfter 90))
  | .code860B => interpretationOf library mortgageInterestsAndLeviesCode mortgageInterestsAndLeviesPlan
      .mortgageInterestsAndLevies .mortgageInterestsAndLevies mortgageInterestsAndLevies_every_paragraph (.code860B interest110Rate)
  | .code860C => interpretationOf library mortgageInterestsAndLeviesCode mortgageInterestsAndLeviesPlan
      .mortgageInterestsAndLevies .mortgageInterestsAndLevies mortgageInterestsAndLevies_every_paragraph (.code860C lossOnResidual)
  | .code860D => interpretationOf library mortgageInterestsAndLeviesCode mortgageInterestsAndLeviesPlan
      .mortgageInterestsAndLevies .mortgageInterestsAndLevies mortgageInterestsAndLevies_every_paragraph (.code860D (TaxLaw.EntityIncomeLaw.endsAfter 91))
  | .code860E => interpretationOf library mortgageInterestsAndLeviesCode mortgageInterestsAndLeviesPlan
      .mortgageInterestsAndLevies .mortgageInterestsAndLevies mortgageInterestsAndLevies_every_paragraph (.code860E (uncertainCertificate true))
  | .code860F => interpretationOf library mortgageInterestsAndLeviesCode mortgageInterestsAndLeviesPlan
      .mortgageInterestsAndLevies .mortgageInterestsAndLevies mortgageInterestsAndLevies_every_paragraph (.code860F (mortgageSalePlan 90))
  | .code860G => interpretationOf library mortgageInterestsAndLeviesCode mortgageInterestsAndLeviesPlan
      .mortgageInterestsAndLevies .mortgageInterestsAndLevies mortgageInterestsAndLevies_every_paragraph (.code860G (residualReserve 15000))
  | .code856 => interpretationOf library realtyEligibilityYearCode realtyEligibilityYearPlan
      .realtyEligibilityYear .realtyEligibilityYear realtyEligibilityYear_every_paragraph (.code856 (trustContractorCharges 2000))
  | .code857 => interpretationOf library trustIncomeRecordsCode trustIncomeRecordsPlan
      .trustIncomeRecords .trustIncomeRecords trustIncomeRecords_every_paragraph (.code857 (realtyLedgerExample 7))
  | .tax51 => interpretationOf library californiaLienValuationCode californiaLienValuationPlan
      .californiaLienValuation .californiaLienValuation californiaLienValuation_every_paragraph (.tax51 (landUpHouseDown true))
  | .tax51z5 => interpretationOf library californiaLienValuationCode californiaLienValuationPlan
      .californiaLienValuation .californiaLienValuation californiaLienValuation_every_paragraph (.tax51z5 ⟨true,.mechanicalWithoutJudgment true,2021,⟨2025,5,3⟩,⟨2025,7,2⟩,true,true,52000000,41000000⟩)
  | .tax52 => interpretationOf library californiaLienValuationCode californiaLienValuationPlan
      .californiaLienValuation .californiaLienValuation californiaLienValuation_every_paragraph (.tax52 .timber3j)
  | .tax53 => interpretationOf library californiaLienValuationCode californiaLienValuationPlan
      .californiaLienValuation .californiaLienValuation californiaLienValuation_every_paragraph (.tax53 ⟨true,true,14,true,true,true,true,6000000,2800000,800000⟩)
  | .tax80 => interpretationOf library californiaLienValuationCode californiaLienValuationPlan
      .californiaLienValuation .californiaLienValuation californiaLienValuation_every_paragraph (.tax80 ⟨.corrected 2022,2025,true,false⟩)
  | .tax93 => interpretationOf library californiaLienValuationCode californiaLienValuationPlan
      .californiaLienValuation .californiaLienValuation californiaLienValuation_every_paragraph (.tax93 (taxDebtOfParcel 8000))
  | .tax61 => interpretationOf library ownersEntitiesAndLeasesCode ownersEntitiesAndLeasesPlan
      .ownersEntitiesAndLeases .ownersEntitiesAndLeases ownersEntitiesAndLeases_every_paragraph (.tax61 (assignedHomeLease 61))
  | .tax62 => interpretationOf library ownersEntitiesAndLeasesCode ownersEntitiesAndLeasesPlan
      .ownersEntitiesAndLeases .ownersEntitiesAndLeases ownersEntitiesAndLeases_every_paragraph (.tax62 (homeCompanyTransfer 1000000))
  | .tax63 => interpretationOf library ownersEntitiesAndLeasesCode ownersEntitiesAndLeasesPlan
      .ownersEntitiesAndLeases .ownersEntitiesAndLeases ownersEntitiesAndLeases_every_paragraph (.tax63 .dissolutionOrSeparationDecreeOrSettlementIncludingFormer)
  | .tax64 => interpretationOf library ownersEntitiesAndLeasesCode ownersEntitiesAndLeasesPlan
      .ownersEntitiesAndLeases .ownersEntitiesAndLeases ownersEntitiesAndLeases_every_paragraph (.tax64 (TaxLaw.RealEstateLaw.controlCase true false true))
  | .tax64z1 => interpretationOf library ownersEntitiesAndLeasesCode ownersEntitiesAndLeasesPlan
      .ownersEntitiesAndLeases .ownersEntitiesAndLeases ownersEntitiesAndLeases_every_paragraph (.tax64z1 (solarFlipUsed false))
  | .tax65 => interpretationOf library ownersEntitiesAndLeasesCode ownersEntitiesAndLeasesPlan
      .ownersEntitiesAndLeases .ownersEntitiesAndLeases ownersEntitiesAndLeases_every_paragraph (.tax65 (.terminateOriginalInB false true,false))
  | .tax65z1 => interpretationOf library ownersEntitiesAndLeasesCode ownersEntitiesAndLeasesPlan
      .ownersEntitiesAndLeases .ownersEntitiesAndLeases ownersEntitiesAndLeases_every_paragraph (.tax65z1 (TaxLaw.RealEstateLaw.twoDeeds 500000 40000000))
  | .tax66 => interpretationOf library ownersEntitiesAndLeasesCode ownersEntitiesAndLeasesPlan
      .ownersEntitiesAndLeases .ownersEntitiesAndLeases ownersEntitiesAndLeases_every_paragraph (.tax66 (.acquireEmployerControlVotingBps 5000 5001,true))
  | .tax62z1 => interpretationOf library parksAndCoresidentsCode parksAndCoresidentsPlan
      .parksAndCoresidents .parksAndCoresidents parksAndCoresidents_every_paragraph (.tax62z1 TaxLaw.RealEstateLaw.insufficientOwners)
  | .tax62z2 => interpretationOf library parksAndCoresidentsCode parksAndCoresidentsPlan
      .parksAndCoresidents .parksAndCoresidents parksAndCoresidents_every_paragraph (.tax62z2 (sixMonthsToClose 1))
  | .tax62z3 => interpretationOf library parksAndCoresidentsCode parksAndCoresidentsPlan
      .parksAndCoresidents .parksAndCoresidents parksAndCoresidents_every_paragraph (.tax62z3 (TaxLaw.RealEstateLaw.oneSurvivor true))
  | .tax62z5 => interpretationOf library parksAndCoresidentsCode parksAndCoresidentsPlan
      .parksAndCoresidents .parksAndCoresidents parksAndCoresidents_every_paragraph (.tax62z5 (.reports true 2025 (some ⟨2025,5,9⟩)))
  | .tax63z1 => interpretationOf library familyPropertyTransferDateCode familyPropertyTransferDatePlan
      .familyPropertyTransferDate .familyPropertyTransferDate familyPropertyTransferDate_every_paragraph (.tax63z1 (propertyBeforeCut 15))
  | .tax63z2 => interpretationOf library familyPropertyTransferDateCode familyPropertyTransferDatePlan
      .familyPropertyTransferDate .familyPropertyTransferDate familyPropertyTransferDate_every_paragraph (.tax63z2 (parentHouseAdvance 16))
  | .tax63z2y2021 => interpretationOf library familyPropertyTransferDateCode familyPropertyTransferDatePlan
      .familyPropertyTransferDate .familyPropertyTransferDate familyPropertyTransferDate_every_paragraph (.tax63z2y2021 (reassessedAfterFire false))
  | .tax68 => interpretationOf library substituteRealtyAfterLossCode substituteRealtyAfterLossPlan
      .substituteRealtyAfterLoss .substituteRealtyAfterLoss substituteRealtyAfterLoss_every_paragraph (.tax68 (municipalTaking 1))
  | .tax69 => interpretationOf library substituteRealtyAfterLossCode substituteRealtyAfterLossPlan
      .substituteRealtyAfterLoss .substituteRealtyAfterLoss substituteRealtyAfterLoss_every_paragraph (.tax69 (TaxLaw.Conditional.halfSite true 10000 false))
  | .tax69z3 => interpretationOf library substituteRealtyAfterLossCode substituteRealtyAfterLossPlan
      .substituteRealtyAfterLoss .substituteRealtyAfterLoss substituteRealtyAfterLoss_every_paragraph (.tax69z3 (yearThreeOutOfCounty 1150000))
  | .tax69z4 => interpretationOf library substituteRealtyAfterLossCode substituteRealtyAfterLossPlan
      .substituteRealtyAfterLoss .substituteRealtyAfterLoss substituteRealtyAfterLoss_every_paragraph (.tax69z4 (toxicSalePrice 150000))
  | .tax70z5 => interpretationOf library substituteRealtyAfterLossCode substituteRealtyAfterLossPlan
      .substituteRealtyAfterLoss .substituteRealtyAfterLoss substituteRealtyAfterLoss_every_paragraph (.tax70z5 (TaxLaw.Build.camp 250001 740000))
  | .tax69z5 => interpretationOf library baseTransferToResidenceCode baseTransferToResidencePlan
      .baseTransferToResidence .baseTransferToResidence baseTransferToResidence_every_paragraph (.tax69z5 (originalAndReplacement false))
  | .tax69z6 => interpretationOf library baseTransferToResidenceCode baseTransferToResidencePlan
      .baseTransferToResidence .baseTransferToResidence baseTransferToResidence_every_paragraph (.tax69z6 (repeatSeniorMove 3 true))
  | .tax70 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax70 (.onePart true (.calamity true true false) 250000))
  | .tax72 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax72 (.occupancyOrCompletion, ⟨2025,12,3⟩))
  | .tax73 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax73 (roofFirstSale true ⟨2025,7,30⟩))
  | .tax74 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax74 (newBuildingAlarm true))
  | .tax74z3 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax74z3 (TaxLaw.RealEstateLaw.moreAccessible true))
  | .tax74z5 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax74z5 (TaxLaw.RealEstateLaw.shake 30))
  | .tax74z6 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax74z6 (TaxLaw.RealEstateLaw.moreAccessible false))
  | .tax74z7 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax74z7 (TaxLaw.ReplacementLaw.restoration 0))
  | .tax74z8 => interpretationOf library excludeNewConstructionCode excludeNewConstructionPlan
      .excludeNewConstruction .excludeNewConstruction excludeNewConstruction_every_paragraph (.tax74z8 (roofFirstSale false ⟨2025,7,30⟩))
  | .tax75 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75 ⟨true,.real,true,true⟩)
  | .tax75z1 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75z1 (5000,-800,false))
  | .tax75z5 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75z5 (.newPublicMonthToMonth 50000))
  | .tax75z10 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75z10 (⟨2025,1,20⟩,.changedInterest 750000 (some 400000)))
  | .tax75z11 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75z11 (TaxLaw.Supp.house false))
  | .tax75z12 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75z12 (builderRentalPeriods 5))
  | .tax75z15 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75z15 (⟨1987,7,21⟩,true))
  | .tax75z40 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75z40 (TaxLaw.Supp.house false,true))
  | .tax75z41 => interpretationOf library supplementalValuesByRollCode supplementalValuesByRollPlan
      .supplementalValuesByRoll .supplementalValuesByRoll supplementalValuesByRoll_every_paragraph (.tax75z41 (TaxLaw.Supp.house false))
  | .suppClaim => interpretationOf library supplementExemptionAndAppealCode supplementExemptionAndAppealPlan
      .supplementExemptionAndAppeal .supplementExemptionAndAppeal supplementExemptionAndAppeal_every_paragraph (.suppClaim (schoolSameUsePurchase 2026,false))
  | .beforeSchoolClaim => interpretationOf library supplementExemptionAndAppealCode supplementExemptionAndAppealPlan
      .supplementExemptionAndAppeal .supplementExemptionAndAppeal supplementExemptionAndAppeal_every_paragraph (.beforeSchoolClaim (schoolSameUsePurchase 2025,false))
  | .extendedUseTest => interpretationOf library supplementExemptionAndAppealCode supplementExemptionAndAppealPlan
      .supplementExemptionAndAppeal .supplementExemptionAndAppeal supplementExemptionAndAppeal_every_paragraph (.extendedUseTest (TaxLaw.RealEstateLaw.lateMember false 180))
  | .explainSupplement => interpretationOf library supplementExemptionAndAppealCode supplementExemptionAndAppealPlan
      .supplementExemptionAndAppeal .supplementExemptionAndAppeal supplementExemptionAndAppeal_every_paragraph (.explainSupplement (⟨2025,5,31⟩,true,TaxLaw.Supp.fall true))
  | .negativeClaim => interpretationOf library supplementExemptionAndAppealCode supplementExemptionAndAppealPlan
      .supplementExemptionAndAppeal .supplementExemptionAndAppeal supplementExemptionAndAppeal_every_paragraph (.negativeClaim (negSuppBill 91 1000))

def catalog : List Code := [
  .code402, .code402A, .code403, .code414, .code401,
  .code444, .code446, .code447, .code448, .code464,
  .code481, .code453, .code453A, .code453B, .code483,
  .code451, .code454, .code455, .code456, .code458,
  .code460, .code461, .code465, .code469, .code468,
  .code468A, .code468B, .code475, .code702, .code703,
  .code704, .code705, .code706, .code707, .code709,
  .code761, .code721, .code724, .code731, .code732,
  .code733, .code734, .code735, .code736, .code737,
  .code743, .code751, .code752, .code755, .code851,
  .code853, .code853A, .code854, .code855, .code858,
  .code859, .code860, .code852, .code860A, .code860B,
  .code860C, .code860D, .code860E, .code860F, .code860G,
  .code856, .code857, .tax51, .tax51z5, .tax52,
  .tax53, .tax80, .tax93, .tax61, .tax62,
  .tax63, .tax64, .tax64z1, .tax65, .tax65z1,
  .tax66, .tax62z1, .tax62z2, .tax62z3, .tax62z5,
  .tax63z1, .tax63z2, .tax63z2y2021, .tax68, .tax69,
  .tax69z3, .tax69z4, .tax70z5, .tax69z5, .tax69z6,
  .tax70, .tax72, .tax73, .tax74, .tax74z3,
  .tax74z5, .tax74z6, .tax74z7, .tax74z8, .tax75,
  .tax75z1, .tax75z5, .tax75z10, .tax75z11, .tax75z12,
  .tax75z15, .tax75z40, .tax75z41, .suppClaim, .beforeSchoolClaim,
  .extendedUseTest, .explainSupplement, .negativeClaim]
end TaxLaw.CorporateEarningsAmountsFromEmployerPlansLaw

import TaxLaw.BusinessCreditsWithholdOnPaymentsRules
namespace TaxLaw.BusinessCreditsWithholdOnPaymentsLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def withholdOnPaymentsCode : WithholdingAtSource → Code
  | .deductFromWages .. => .deductFromWages

theorem withholdOnPayments_every_paragraph (x : WithholdingAtSource) :
    coveredRows (wageDeductionPlan x) (withholdOnPaymentsCode x).words ∧
    consequence ⟨withholdOnPaymentsCode x,some true,.withholdOnPayments x⟩ = .effect (.withholdOnPayments (decidePlan (wageDeductionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def acquiredRightsCode : GoodwillQuestion → Code
  | .intangibleBasis .. => .intangibleBasis

theorem acquiredRights_every_paragraph (x : GoodwillQuestion) :
    coveredRows (goodwillPlan x) (acquiredRightsCode x).words ∧
    consequence ⟨acquiredRightsCode x,some true,.acquiredRights x⟩ = .effect (.acquiredRights (decidePlan (goodwillPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def financedPoliciesCode : InsuranceExpenseQuestion → Code
  | .insuranceFinancing .. => .insuranceFinancing

theorem financedPolicies_every_paragraph (x : InsuranceExpenseQuestion) :
    coveredRows (insuranceExpensePlan x) (financedPoliciesCode x).words ∧
    consequence ⟨financedPoliciesCode x,some true,.financedPolicies x⟩ = .effect (.financedPolicies (decidePlan (insuranceExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ordinaryVoucherCode : ExpenseLimitation → Code
  | .businessCost .. => .businessCost

theorem ordinaryVoucher_every_paragraph (x : ExpenseLimitation) :
    coveredRows (expenseVoucherPlan x) (ordinaryVoucherCode x).words ∧
    consequence ⟨ordinaryVoucherCode x,some true,.ordinaryVoucher x⟩ = .effect (.ordinaryVoucher (decidePlan (expenseVoucherPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def insuredEmployeesCode : GroupTermRules → Code
  | .planTerms .. => .planTerms
  | .annualStatement .. => .annualStatement

theorem insuredEmployees_every_paragraph (x : GroupTermRules) :
    coveredRows (groupTermPlan x) (insuredEmployeesCode x).words ∧
    consequence ⟨insuredEmployeesCode x,some true,.insuredEmployees x⟩ = .effect (.insuredEmployees (decidePlan (groupTermPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employerRecordsCode : WorkerRecords → Code
  | .wageDisclosure .. => .wageDisclosure
  | .tippedDisclosure .. => .tippedDisclosure

theorem employerRecords_every_paragraph (x : WorkerRecords) :
    coveredRows (disclosurePlan x) (employerRecordsCode x).words ∧
    consequence ⟨employerRecordsCode x,some true,.employerRecords x⟩ = .effect (.employerRecords (decidePlan (disclosurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def securityClosingsCode : SecurityClosingFacts → Code
  | .shortBorrow .. => .shortBorrow
  | .optionDisposition .. => .optionDisposition
  | .rightEnds .. => .rightEnds
  | .securityFuture .. => .securityFuture

theorem securityClosings_every_paragraph (x : SecurityClosingFacts) :
    coveredRows (securityClosingsPlan x) (securityClosingsCode x).words ∧
    consequence ⟨securityClosingsCode x,some true,.securityClosings x⟩ = .effect (.securityClosings (decidePlan (securityClosingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def futuresRecognitionCode : QualifiedMarketFacts → Code
  | .qualifiedContract .. => .qualifiedContract

theorem futuresRecognition_every_paragraph (x : QualifiedMarketFacts) :
    coveredRows (futuresRecognitionPlan x) (futuresRecognitionCode x).words ∧
    consequence ⟨futuresRecognitionCode x,some true,.futuresRecognition x⟩ = .effect (.futuresRecognition (decidePlan (futuresRecognitionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def syntheticResultsCode : SyntheticTransactions → Code
  | .returnForTime .. => .returnForTime
  | .lockedGain .. => .lockedGain
  | .longExposure .. => .longExposure

theorem syntheticResults_every_paragraph (x : SyntheticTransactions) :
    coveredRows (syntheticResultsPlan x) (syntheticResultsCode x).words ∧
    consequence ⟨syntheticResultsCode x,some true,.syntheticResults x⟩ = .effect (.syntheticResults (decidePlan (syntheticResultsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def issuePricesCode : DebtPricingCases → Code
  | .issueDiscount .. => .issueDiscount
  | .financeProperty .. => .financeProperty
  | .cashMethod .. => .cashMethod
  | .issueRecord .. => .issueRecord

theorem issuePrices_every_paragraph (x : DebtPricingCases) :
    coveredRows (issuePricesPlan x) (issuePricesCode x).words ∧
    consequence ⟨issuePricesCode x,some true,.issuePrices x⟩ = .effect (.issuePrices (decidePlan (issuePricesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def bondDiscountCode : BondDiscountCases → Code
  | .dailyOID .. => .dailyOID
  | .discountRecovery .. => .discountRecovery
  | .deferredExpense .. => .deferredExpense
  | .marketBond .. => .marketBond
  | .exemptOriginal .. => .exemptOriginal

theorem bondDiscount_every_paragraph (x : BondDiscountCases) :
    coveredRows (bondDiscountPlan x) (bondDiscountCode x).words ∧
    consequence ⟨bondDiscountCode x,some true,.bondDiscount x⟩ = .effect (.bondDiscount (decidePlan (bondDiscountPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def billIncomeCode : ObligationPeriods → Code
  | .redemption .. => .redemption
  | .shortCoupon .. => .shortCoupon
  | .billExpense .. => .billExpense
  | .billBasis .. => .billBasis
  | .registeredDebt .. => .registeredDebt

theorem billIncome_every_paragraph (x : ObligationPeriods) :
    coveredRows (billIncomePlan x) (billIncomeCode x).words ∧
    consequence ⟨billIncomeCode x,some true,.billIncome x⟩ = .effect (.billIncome (decidePlan (billIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stripPurchasesCode : SeparatedInterest → Code
  | .separateCoupon .. => .separateCoupon

theorem stripPurchases_every_paragraph (x : SeparatedInterest) :
    coveredRows (stripPurchasesPlan x) (stripPurchasesCode x).words ∧
    consequence ⟨stripPurchasesCode x,some true,.stripPurchases x⟩ = .effect (.stripPurchases (decidePlan (stripPurchasesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fundDefinitionsCode : FundDefinition → Code
  | .company .. => .company
  | .shareholder .. => .shareholder

theorem fundDefinitions_every_paragraph (x : FundDefinition) :
    coveredRows (fundDefinitionsPlan x) (fundDefinitionsCode x).words ∧
    consequence ⟨fundDefinitionsCode x,some true,.fundDefinitions x⟩ = .effect (.fundDefinitions (decidePlan (fundDefinitionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def excessReturnsCode : ExcessTaxReading → Code
  | .delayed .. => .delayed

theorem excessReturns_every_paragraph (x : ExcessTaxReading) :
    coveredRows (excessReturnsPlan x) (excessReturnsCode x).words ∧
    consequence ⟨excessReturnsCode x,some true,.excessReturns x⟩ = .effect (.excessReturns (decidePlan (excessReturnsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def qefObligationsCode : ElectingFundRead → Code
  | .earnings .. => .earnings
  | .payment .. => .payment
  | .election .. => .election

theorem qefObligations_every_paragraph (x : ElectingFundRead) :
    coveredRows (qefObligationsPlan x) (qefObligationsCode x).words ∧
    consequence ⟨qefObligationsCode x,some true,.qefObligations x⟩ = .effect (.qefObligations (decidePlan (qefObligationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignMarkCode : ForeignMarkQuestion → Code
  | .traded .. => .traded

theorem foreignMark_every_paragraph (x : ForeignMarkQuestion) :
    coveredRows (foreignMarkPlan x) (foreignMarkCode x).words ∧
    consequence ⟨foreignMarkCode x,some true,.foreignMark x⟩ = .effect (.foreignMark (decidePlan (foreignMarkPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def farmAndFishCode : FarmingElection → Code
  | .average .. => .average
  | .selfEmployed .. => .selfEmployed

theorem farmAndFish_every_paragraph (x : FarmingElection) :
    coveredRows (farmAndFishPlan x) (farmAndFishCode x).words ∧
    consequence ⟨farmAndFishCode x,some true,.farmAndFish x⟩ = .effect (.farmAndFish (decidePlan (farmAndFishPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def errorYearsCode : ErrorYearQuestion → Code
  | .reopen .. => .reopen
  | .circumstance .. => .circumstance
  | .finality .. => .finality
  | .recompute .. => .recompute

theorem errorYears_every_paragraph (x : ErrorYearQuestion) :
    coveredRows (errorYearsPlan x) (errorYearsCode x).words ∧
    consequence ⟨errorYearsCode x,some true,.errorYears x⟩ = .effect (.errorYears (decidePlan (errorYearsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recoveredPropertyCode : ExpropriationQuestion → Code
  | .loss .. => .loss

theorem recoveredProperty_every_paragraph (x : ExpropriationQuestion) :
    coveredRows (recoveredPropertyPlan x) (recoveredPropertyCode x).words ∧
    consequence ⟨recoveredPropertyCode x,some true,.recoveredProperty x⟩ = .effect (.recoveredProperty (decidePlan (recoveredPropertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def vesselElectionsCode : MerchantQualification → Code
  | .elect .. => .elect
  | .operate .. => .operate

theorem vesselElections_every_paragraph (x : MerchantQualification) :
    coveredRows (vesselElectionsPlan x) (vesselElectionsCode x).words ∧
    consequence ⟨vesselElectionsCode x,some true,.vesselElections x⟩ = .effect (.vesselElections (decidePlan (vesselElectionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def freightReturnsCode : TransportationQuestion → Code
  | .tonnageTax .. => .tonnageTax
  | .notional .. => .notional
  | .services .. => .services
  | .excluded .. => .excluded
  | .credit .. => .credit
  | .rollover .. => .rollover

theorem freightReturns_every_paragraph (x : TransportationQuestion) :
    coveredRows (freightReturnsPlan x) (freightReturnsCode x).words ∧
    consequence ⟨freightReturnsCode x,some true,.freightReturns x⟩ = .effect (.freightReturns (decidePlan (freightReturnsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def bankruptEntitiesCode : BankruptReading → Code
  | .individual .. => .individual
  | .other .. => .other

theorem bankruptEntities_every_paragraph (x : BankruptReading) :
    coveredRows (bankruptEntitiesPlan x) (bankruptEntitiesCode x).words ∧
    consequence ⟨bankruptEntitiesCode x,some true,.bankruptEntities x⟩ = .effect (.bankruptEntities (decidePlan (bankruptEntitiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def opportunityZonesCode : ZoneAssets → Code
  | .tract .. => .tract
  | .benefits .. => .benefits

theorem opportunityZones_every_paragraph (x : ZoneAssets) :
    coveredRows (opportunityZonesPlan x) (opportunityZonesCode x).words ∧
    consequence ⟨opportunityZonesCode x,some true,.opportunityZones x⟩ = .effect (.opportunityZones (decidePlan (opportunityZonesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fatcaIncomeCode : ForeignPayeeRead → Code
  | .institution .. => .institution
  | .otherEntity .. => .otherEntity
  | .beneficial .. => .beneficial
  | .agent .. => .agent

theorem fatcaIncome_every_paragraph (x : ForeignPayeeRead) :
    coveredRows (fatcaIncomePlan x) (fatcaIncomeCode x).words ∧
    consequence ⟨fatcaIncomeCode x,some true,.fatcaIncome x⟩ = .effect (.fatcaIncome (decidePlan (fatcaIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def beneficiaryInterestsCode : GenerationalQuestions → Code
  | .placement .. => .placement
  | .party .. => .party
  | .skipPerson .. => .skipPerson

theorem beneficiaryInterests_every_paragraph (x : GenerationalQuestions) :
    coveredRows (beneficiaryInterestsPlan x) (beneficiaryInterestsCode x).words ∧
    consequence ⟨beneficiaryInterestsCode x,some true,.beneficiaryInterests x⟩ = .effect (.beneficiaryInterests (decidePlan (beneficiaryInterestsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def skipTaxCode : SkipTaxQuestions → Code
  | .imposition .. => .imposition
  | .product .. => .product
  | .payer .. => .payer
  | .transfer .. => .transfer
  | .occasion .. => .occasion
  | .distribution .. => .distribution
  | .termination .. => .termination
  | .direct .. => .direct
  | .property .. => .property
  | .rate .. => .rate
  | .procedure .. => .procedure
  | .report .. => .report

theorem skipTax_every_paragraph (x : SkipTaxQuestions) :
    coveredRows (skipTaxPlan x) (skipTaxCode x).words ∧
    consequence ⟨skipTaxCode x,some true,.skipTax x⟩ = .effect (.skipTax (decidePlan (skipTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def skipExemptionCode : ExemptionQuestions → Code
  | .power .. => .power
  | .priority .. => .priority
  | .ratio .. => .ratio
  | .successive .. => .successive
  | .later .. => .later
  | .oversight .. => .oversight

theorem skipExemption_every_paragraph (x : ExemptionQuestions) :
    coveredRows (skipExemptionPlan x) (skipExemptionCode x).words ∧
    consequence ⟨skipExemptionCode x,some true,.skipExemption x⟩ = .effect (.skipExemption (decidePlan (skipExemptionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def coveredReceiptsCode : AnnualExpatriateQuestions → Code
  | .receipts .. => .receipts

theorem coveredReceipts_every_paragraph (x : AnnualExpatriateQuestions) :
    coveredRows (coveredReceiptsPlan x) (coveredReceiptsCode x).words ∧
    consequence ⟨coveredReceiptsCode x,some true,.coveredReceipts x⟩ = .effect (.coveredReceipts (decidePlan (coveredReceiptsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def familyAssetsCode : FamilyAssetQuestions → Code
  | .shares .. => .shares
  | .term .. => .term
  | .sale .. => .sale
  | .rights .. => .rights

theorem familyAssets_every_paragraph (x : FamilyAssetQuestions) :
    coveredRows (familyAssetsPlan x) (familyAssetsCode x).words ∧
    consequence ⟨familyAssetsCode x,some true,.familyAssets x⟩ = .effect (.familyAssets (decidePlan (familyAssetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def nonWageTaxCode : PayeeQuestions → Code
  | .pension .. => .pension
  | .backup .. => .backup

theorem nonWageTax_every_paragraph (x : PayeeQuestions) :
    coveredRows (nonWageTaxPlan x) (nonWageTaxCode x).words ∧
    consequence ⟨nonWageTaxCode x,some true,.nonWageTax x⟩ = .effect (.nonWageTax (decidePlan (nonWageTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .deductFromWages => interpretationOf library withholdOnPaymentsCode wageDeductionPlan
      .withholdOnPayments .withholdOnPayments withholdOnPayments_every_paragraph (.deductFromWages wageAndRequests)
  | .intangibleBasis => interpretationOf library acquiredRightsCode goodwillPlan
      .acquiredRights .acquiredRights acquiredRights_every_paragraph (.intangibleBasis (rightsPurchase true))
  | .insuranceFinancing => interpretationOf library financedPoliciesCode insuranceExpensePlan
      .financedPolicies .financedPolicies financedPolicies_every_paragraph (.insuranceFinancing (borrowingExample 2000))
  | .businessCost => interpretationOf library ordinaryVoucherCode expenseVoucherPlan
      .ordinaryVoucher .ordinaryVoucher ordinaryVoucher_every_paragraph (.businessCost (workerCanteen 2025 .ordinary))
  | .planTerms => interpretationOf library insuredEmployeesCode groupTermPlan
      .insuredEmployees .insuredEmployees insuredEmployees_every_paragraph (.planTerms (preferredPlan 84))
  | .annualStatement => interpretationOf library insuredEmployeesCode groupTermPlan
      .insuredEmployees .insuredEmployees insuredEmployees_every_paragraph (.annualStatement manualLifeExample)
  | .wageDisclosure => interpretationOf library employerRecordsCode disclosurePlan
      .employerRecords .employerRecords employerRecords_every_paragraph (.wageDisclosure (tippedW2 true))
  | .tippedDisclosure => interpretationOf library employerRecordsCode disclosurePlan
      .employerRecords .employerRecords employerRecords_every_paragraph (.tippedDisclosure (lastMonthTips 220000))
  | .shortBorrow => interpretationOf library securityClosingsCode securityClosingsPlan
      .securityClosings .securityClosings securityClosings_every_paragraph (.shortBorrow (partialShort false))
  | .optionDisposition => interpretationOf library securityClosingsCode securityClosingsPlan
      .securityClosings .securityClosings securityClosings_every_paragraph (.optionDisposition (expiresWithShares true))
  | .rightEnds => interpretationOf library securityClosingsCode securityClosingsPlan
      .securityClosings .securityClosings securityClosings_every_paragraph (.rightEnds (expiredRight false))
  | .securityFuture => interpretationOf library securityClosingsCode securityClosingsPlan
      .securityClosings .securityClosings securityClosings_every_paragraph (.securityFuture (sellStockFuture true))
  | .qualifiedContract => interpretationOf library futuresRecognitionCode futuresRecognitionPlan
      .futuresRecognition .futuresRecognition futuresRecognition_every_paragraph (.qualifiedContract (broadOption false))
  | .returnForTime => interpretationOf library syntheticResultsCode syntheticResultsPlan
      .syntheticResults .syntheticResults syntheticResults_every_paragraph (.returnForTime (accruedForward 30000))
  | .lockedGain => interpretationOf library syntheticResultsCode syntheticResultsPlan
      .syntheticResults .syntheticResults syntheticResults_every_paragraph (.lockedGain (renewedShareLock 31))
  | .longExposure => interpretationOf library syntheticResultsCode syntheticResultsPlan
      .syntheticResults .syntheticResults syntheticResults_every_paragraph (.longExposure (longIndex true))
  | .issueDiscount => interpretationOf library issuePricesCode issuePricesPlan
      .issuePrices .issuePrices issuePrices_every_paragraph (.issueDiscount (bondAndWarrant 99000))
  | .financeProperty => interpretationOf library issuePricesCode issuePricesPlan
      .issuePrices .issuePrices issuePrices_every_paragraph (.financeProperty (decemberInstallment true))
  | .cashMethod => interpretationOf library issuePricesCode issuePricesPlan
      .issuePrices .issuePrices issuePrices_every_paragraph (.cashMethod (cashFinancedSale 5211900))
  | .issueRecord => interpretationOf library issuePricesCode issuePricesPlan
      .issuePrices .issuePrices issuePrices_every_paragraph (.issueRecord (bondAndWarrant 95000))
  | .dailyOID => interpretationOf library bondDiscountCode bondDiscountPlan
      .bondDiscount .bondDiscount bondDiscount_every_paragraph (.dailyOID (premiumExample false))
  | .discountRecovery => interpretationOf library bondDiscountCode bondDiscountPlan
      .bondDiscount .bondDiscount bondDiscount_every_paragraph (.discountRecovery (discountInMarket 99000))
  | .deferredExpense => interpretationOf library bondDiscountCode bondDiscountPlan
      .bondDiscount .bondDiscount bondDiscount_every_paragraph (.deferredExpense debtInExchange)
  | .marketBond => interpretationOf library bondDiscountCode bondDiscountPlan
      .bondDiscount .bondDiscount bondDiscount_every_paragraph (.marketBond (discountInMarket 99001))
  | .exemptOriginal => interpretationOf library bondDiscountCode bondDiscountPlan
      .bondDiscount .bondDiscount bondDiscount_every_paragraph (.exemptOriginal (premiumExample true))
  | .redemption => interpretationOf library billIncomeCode billIncomePlan
      .billIncome .billIncome billIncome_every_paragraph (.redemption (billRedemption true))
  | .shortCoupon => interpretationOf library billIncomeCode billIncomePlan
      .billIncome .billIncome billIncome_every_paragraph (.shortCoupon (yearCrossingBill true))
  | .billExpense => interpretationOf library billIncomeCode billIncomePlan
      .billIncome .billIncome billIncome_every_paragraph (.billExpense (yearCrossingBill false))
  | .billBasis => interpretationOf library billIncomeCode billIncomePlan
      .billIncome .billIncome billIncome_every_paragraph (.billBasis compoundingBill)
  | .registeredDebt => interpretationOf library billIncomeCode billIncomePlan
      .billIncome .billIncome billIncome_every_paragraph (.registeredDebt (unregisteredNote false))
  | .separateCoupon => interpretationOf library stripPurchasesCode stripPurchasesPlan
      .stripPurchases .stripPurchases stripPurchases_every_paragraph (.separateCoupon (TaxLaw.Coupon.pieces true))
  | .company => interpretationOf library fundDefinitionsCode fundDefinitionsPlan
      .fundDefinitions .fundDefinitions fundDefinitions_every_paragraph (.company (ownershipPfic 2499))
  | .shareholder => interpretationOf library fundDefinitionsCode fundDefinitionsPlan
      .fundDefinitions .fundDefinitions fundDefinitions_every_paragraph (.shareholder (ownershipPfic 2500))
  | .delayed => interpretationOf library excessReturnsCode excessReturnsPlan
      .excessReturns .excessReturns excessReturns_every_paragraph (.delayed (chargeLot .sale))
  | .earnings => interpretationOf library qefObligationsCode qefObligationsPlan
      .qefObligations .qefObligations qefObligations_every_paragraph (.earnings annualShareExample)
  | .payment => interpretationOf library qefObligationsCode qefObligationsPlan
      .qefObligations .qefObligations qefObligations_every_paragraph (.payment (extensionExample 14200))
  | .election => interpretationOf library qefObligationsCode qefObligationsPlan
      .qefObligations .qefObligations qefObligations_every_paragraph (.election annualShareExample.election)
  | .traded => interpretationOf library foreignMarkCode foreignMarkPlan
      .foreignMark .foreignMark foreignMark_every_paragraph (.traded (entryBasisCase true))
  | .average => interpretationOf library farmAndFishCode farmAndFishPlan
      .farmAndFish .farmAndFish farmAndFish_every_paragraph (.average gearDisposition)
  | .selfEmployed => interpretationOf library farmAndFishCode farmAndFishPlan
      .farmAndFish .farmAndFish farmAndFish_every_paragraph (.selfEmployed ⟨false,12000000,true⟩)
  | .reopen => interpretationOf library errorYearsCode errorYearsPlan
      .errorYears .errorYears errorYears_every_paragraph (.reopen (julyRelief 8))
  | .circumstance => interpretationOf library errorYearsCode errorYearsPlan
      .errorYears .errorYears errorYears_every_paragraph (.circumstance (unreportedRemedy true))
  | .finality => interpretationOf library errorYearsCode errorYearsPlan
      .errorYears .errorYears errorYears_every_paragraph (.finality (julyRelief 9))
  | .recompute => interpretationOf library errorYearsCode errorYearsPlan
      .errorYears .errorYears errorYears_every_paragraph (.recompute revisedAgreement)
  | .loss => interpretationOf library recoveredPropertyCode recoveredPropertyPlan
      .recoveredProperty .recoveredProperty recoveredProperty_every_paragraph (.loss recoveredDebt)
  | .elect => interpretationOf library vesselElectionsCode vesselElectionsPlan
      .vesselElections .vesselElections vesselElections_every_paragraph (.elect (maritimeCompany 16))
  | .operate => interpretationOf library vesselElectionsCode vesselElectionsPlan
      .vesselElections .vesselElections vesselElections_every_paragraph (.operate (zoneAnalysis 30))
  | .tonnageTax => interpretationOf library freightReturnsCode freightReturnsPlan
      .freightReturns .freightReturns freightReturns_every_paragraph (.tonnageTax (merchantFleet 16))
  | .notional => interpretationOf library freightReturnsCode freightReturnsPlan
      .freightReturns .freightReturns freightReturns_every_paragraph (.notional (zoneAnalysis 30))
  | .services => interpretationOf library freightReturnsCode freightReturnsPlan
      .freightReturns .freightReturns freightReturns_every_paragraph (.services merchantAccounts)
  | .excluded => interpretationOf library freightReturnsCode freightReturnsPlan
      .freightReturns .freightReturns freightReturns_every_paragraph (.excluded merchantAccounts)
  | .credit => interpretationOf library freightReturnsCode freightReturnsPlan
      .freightReturns .freightReturns freightReturns_every_paragraph (.credit (merchantFleet 16))
  | .rollover => interpretationOf library freightReturnsCode freightReturnsPlan
      .freightReturns .freightReturns freightReturns_every_paragraph (.rollover twoReplacementShips)
  | .individual => interpretationOf library bankruptEntitiesCode bankruptEntitiesPlan
      .bankruptEntities .bankruptEntities bankruptEntities_every_paragraph (.individual (debtorAccounts false))
  | .other => interpretationOf library bankruptEntitiesCode bankruptEntitiesPlan
      .bankruptEntities .bankruptEntities bankruptEntities_every_paragraph (.other {(debtorAccounts true).caseFile.petition with individual := false})
  | .tract => interpretationOf library opportunityZonesCode opportunityZonesPlan
      .opportunityZones .opportunityZones opportunityZones_every_paragraph (.tract (designationExample 50))
  | .benefits => interpretationOf library opportunityZonesCode opportunityZonesPlan
      .opportunityZones .opportunityZones opportunityZones_every_paragraph (.benefits (zoneMembership 17))
  | .institution => interpretationOf library fatcaIncomeCode fatcaIncomePlan
      .fatcaIncome .fatcaIncome fatcaIncome_every_paragraph (.institution (paidInstitution false))
  | .otherEntity => interpretationOf library fatcaIncomeCode fatcaIncomePlan
      .fatcaIncome .fatcaIncome fatcaIncome_every_paragraph (.otherEntity (privateDividend 1001))
  | .beneficial => interpretationOf library fatcaIncomeCode fatcaIncomePlan
      .fatcaIncome .fatcaIncome fatcaIncome_every_paragraph (.beneficial (privateDividend 1000))
  | .agent => interpretationOf library fatcaIncomeCode fatcaIncomePlan
      .fatcaIncome .fatcaIncome fatcaIncome_every_paragraph (.agent (paidInstitution false))
  | .placement => interpretationOf library beneficiaryInterestsCode beneficiaryInterestsPlan
      .beneficiaryInterests .beneficiaryInterests beneficiaryInterests_every_paragraph (.placement (unrelatedBirthday 2))
  | .party => interpretationOf library beneficiaryInterestsCode beneficiaryInterestsPlan
      .beneficiaryInterests .beneficiaryInterests beneficiaryInterests_every_paragraph (.party reverseMaritalTrust)
  | .skipPerson => interpretationOf library beneficiaryInterestsCode beneficiaryInterestsPlan
      .beneficiaryInterests .beneficiaryInterests beneficiaryInterests_every_paragraph (.skipPerson trustWithMinor)
  | .imposition => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.imposition (deathSkip true))
  | .product => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.product (deathSkip true))
  | .payer => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.payer (deathSkip true))
  | .transfer => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.transfer (deathSkip true))
  | .occasion => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.occasion (deathSkip true))
  | .distribution => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.distribution (trustTax false))
  | .termination => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.termination (trustTax true))
  | .direct => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.direct (deathSkip true))
  | .property => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.property (deathSkip true))
  | .rate => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.rate giftTaxExample)
  | .procedure => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.procedure (deathSkip true))
  | .report => interpretationOf library skipTaxCode skipTaxPlan
      .skipTax .skipTax skipTax_every_paragraph (.report (deathSkip true))
  | .power => interpretationOf library skipExemptionCode skipExemptionPlan
      .skipExemption .skipExemption skipExemption_every_paragraph (.power ⟨true,true,13988000,30000,2000,false⟩)
  | .priority => interpretationOf library skipExemptionCode skipExemptionPlan
      .skipExemption .skipExemption skipExemption_every_paragraph (.priority (.lifetime (indirectExample 25000)))
  | .ratio => interpretationOf library skipExemptionCode skipExemptionPlan
      .skipExemption .skipExemption skipExemption_every_paragraph (.ratio {basis := .additional 25000 ⟨100000,0,0⟩ 100000 ⟨1,4⟩})
  | .successive => interpretationOf library skipExemptionCode skipExemptionPlan
      .skipExemption .skipExemption skipExemption_every_paragraph (.successive ⟨true,[2,3],⟨1,4⟩,false,true,100000⟩)
  | .later => interpretationOf library skipExemptionCode skipExemptionPlan
      .skipExemption .skipExemption skipExemption_every_paragraph (.later (.transferred ⟨100000,80000,0,true,80000,⟨1,4⟩⟩))
  | .oversight => interpretationOf library skipExemptionCode skipExemptionPlan
      .skipExemption .skipExemption skipExemption_every_paragraph (.oversight mixedNRATrust)
  | .receipts => interpretationOf library coveredReceiptsCode coveredReceiptsPlan
      .coveredReceipts .coveredReceipts coveredReceipts_every_paragraph (.receipts mixedCovered2025)
  | .shares => interpretationOf library familyAssetsCode familyAssetsPlan
      .familyAssets .familyAssets familyAssets_every_paragraph (.shares ⟨closeCorporation,some (paymentTiming true)⟩)
  | .term => interpretationOf library familyAssetsCode familyAssetsPlan
      .familyAssets .familyAssets familyAssets_every_paragraph (.term annuityInTrust)
  | .sale => interpretationOf library familyAssetsCode familyAssetsPlan
      .familyAssets .familyAssets familyAssets_every_paragraph (.sale ⟨true,true,true,false,true,40000,80000⟩)
  | .rights => interpretationOf library familyAssetsCode familyAssetsPlan
      .familyAssets .familyAssets familyAssets_every_paragraph (.rights familyLapse)
  | .pension => interpretationOf library nonWageTaxCode nonWageTaxPlan
      .nonWageTax .nonWageTax nonWageTax_every_paragraph (.pension pensionIncomeCheck)
  | .backup => interpretationOf library nonWageTaxCode nonWageTaxPlan
      .nonWageTax .nonWageTax nonWageTax_every_paragraph (.backup (paymentNetwork 201 19901))

def catalog : List Code := [
  .deductFromWages, .intangibleBasis, .insuranceFinancing, .businessCost, .planTerms,
  .annualStatement, .wageDisclosure, .tippedDisclosure, .shortBorrow, .optionDisposition,
  .rightEnds, .securityFuture, .qualifiedContract, .returnForTime, .lockedGain,
  .longExposure, .issueDiscount, .financeProperty, .cashMethod, .issueRecord,
  .dailyOID, .discountRecovery, .deferredExpense, .marketBond, .exemptOriginal,
  .redemption, .shortCoupon, .billExpense, .billBasis, .registeredDebt,
  .separateCoupon, .company, .shareholder, .delayed, .earnings,
  .payment, .election, .traded, .average, .selfEmployed,
  .reopen, .circumstance, .finality, .recompute, .loss,
  .elect, .operate, .tonnageTax, .notional, .services,
  .excluded, .credit, .rollover, .individual, .other,
  .tract, .benefits, .institution, .otherEntity, .beneficial,
  .agent, .placement, .party, .skipPerson, .imposition,
  .product, .payer, .transfer, .occasion, .distribution,
  .termination, .direct, .property, .rate, .procedure,
  .report, .power, .priority, .ratio, .successive,
  .later, .oversight, .receipts, .shares, .term,
  .sale, .rights, .pension, .backup]
end TaxLaw.BusinessCreditsWithholdOnPaymentsLaw

import TaxLaw.CorporateEarningsShareholderDividendsRules
namespace TaxLaw.CorporateEarningsShareholderDividendsLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def shareholderDividendsCode : CorporateReceipt → Code
  | .dividends243 .. => .dividends243
  | .disallowed24402 .. => .disallowed24402
  | .unitary25106 .. => .unitary25106

theorem shareholderDividends_every_paragraph (x : CorporateReceipt) :
    coveredRows (deductibleReceipts x) (shareholderDividendsCode x).words ∧
    consequence ⟨shareholderDividendsCode x,some true,.shareholderDividends x⟩ = .effect (.shareholderDividends (decidePlan (deductibleReceipts x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recipientPropertyCode : PropertyQuestion → Code
  | .dividend301 .. => .dividend301
  | .meaning317 .. => .meaning317
  | .substitute24452 .. => .substitute24452
  | .reit17324 .. => .reit17324

theorem recipientProperty_every_paragraph (x : PropertyQuestion) :
    coveredRows (stockholderPlan x) (recipientPropertyCode x).words ∧
    consequence ⟨recipientPropertyCode x,some true,.recipientProperty x⟩ = .effect (.recipientProperty (decidePlan (stockholderPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def redemptionExchangeCode : RedemptionExchange → Code
  | .exchange302 .. => .exchange302
  | .notice17322 .. => .notice17322
  | .notice24453 .. => .notice24453

theorem redemptionExchange_every_paragraph (x : RedemptionExchange) :
    coveredRows (exchangePlan302 x) (redemptionExchangeCode x).words ∧
    consequence ⟨redemptionExchangeCode x,some true,.redemptionExchange x⟩ = .effect (.redemptionExchange (decidePlan (exchangePlan302 x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def estateSharesCode : EstateStock → Code
  | .death303 .. => .death303

theorem estateShares_every_paragraph (x : EstateStock) :
    coveredRows (estateStockPlan x) (estateSharesCode x).words ∧
    consequence ⟨estateSharesCode x,some true,.estateShares x⟩ = .effect (.estateShares (decidePlan (estateStockPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def relatedCompaniesCode : RelatedStockTopic → Code
  | .relationship304 .. => .relationship304
  | .foreign24454 .. => .foreign24454

theorem relatedCompanies_every_paragraph (x : RelatedStockTopic) :
    coveredRows (relatedStockPlan x) (relatedCompaniesCode x).words ∧
    consequence ⟨relatedCompaniesCode x,some true,.relatedCompanies x⟩ = .effect (.relatedCompanies (decidePlan (relatedStockPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def endingRecipientsCode : EndingRecipient → Code
  | .exchanged331 .. => .exchanged331
  | .parent332 .. => .parent332
  | .winding346 .. => .winding346
  | .transition24461 .. => .transition24461
  | .district24473 .. => .district24473

theorem endingRecipients_every_paragraph (x : EndingRecipient) :
    coveredRows (endingRecipientPlan x) (endingRecipientsCode x).words ∧
    consequence ⟨endingRecipientsCode x,some true,.endingRecipients x⟩ = .effect (.endingRecipients (decidePlan (endingRecipientPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def endingPropertiesCode : LiquidationPropertyTopic → Code
  | .receipt334 .. => .receipt334
  | .realizes336 .. => .realizes336
  | .protects337 .. => .protects337

theorem endingProperties_every_paragraph (x : LiquidationPropertyTopic) :
    coveredRows (terminalPropertyPlan x) (endingPropertiesCode x).words ∧
    consequence ⟨endingPropertiesCode x,some true,.endingProperties x⟩ = .effect (.endingProperties (decidePlan (terminalPropertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def purchasedCompaniesCode : PurchaseTopic → Code
  | .target338 .. => .target338
  | .choice244511 .. => .choice244511

theorem purchasedCompanies_every_paragraph (x : PurchaseTopic) :
    coveredRows (purchasedCompanyPlan x) (purchasedCompaniesCode x).words ∧
    consequence ⟨purchasedCompaniesCode x,some true,.purchasedCompanies x⟩ = .effect (.purchasedCompanies (decidePlan (purchasedCompanyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def hybridDeductionsCode : HybridTopic → Code
  | .disallowed267A .. => .disallowed267A
  | .state24428 .. => .state24428

theorem hybridDeductions_every_paragraph (x : HybridTopic) :
    coveredRows (hybridDeductionPlan x) (hybridDeductionsCode x).words ∧
    consequence ⟨hybridDeductionsCode x,some true,.hybridDeductions x⟩ = .effect (.hybridDeductions (decidePlan (hybridDeductionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def linkedOwnershipCode : LinkedGroupFacts → Code
  | .stapled269B .. => .stapled269B
  | .california25105 .. => .california25105

theorem linkedOwnership_every_paragraph (x : LinkedGroupFacts) :
    coveredRows (linkedGroupPlan x) (linkedOwnershipCode x).words ∧
    consequence ⟨linkedOwnershipCode x,some true,.linkedOwnership x⟩ = .effect (.linkedOwnership (decidePlan (linkedGroupPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def controlAwardsCode : ChangeOfControlQuestion → Code
  | .excess280G .. => .excess280G
  | .excise4999 .. => .excise4999
  | .restriction243492 .. => .restriction243492

theorem controlAwards_every_paragraph (x : ChangeOfControlQuestion) :
    coveredRows (contingencyPlan x) (controlAwardsCode x).words ∧
    consequence ⟨controlAwardsCode x,some true,.controlAwards x⟩ = .effect (.controlAwards (decidePlan (contingencyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def closingCreditsCode : ClosingCredits → Code
  | .own23201 .. => .own23201
  | .transfers23202 .. => .transfers23202
  | .evidence23203 .. => .evidence23203
  | .time23204 .. => .time23204

theorem closingCredits_every_paragraph (x : ClosingCredits) :
    coveredRows (closingCreditsPlan x) (closingCreditsCode x).words ∧
    consequence ⟨closingCreditsCode x,some true,.closingCredits x⟩ = .effect (.closingCredits (decidePlan (closingCreditsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def firstBusinessYearsCode : StartingYears → Code
  | .union23221 .. => .union23221
  | .first23222 .. => .first23222
  | .short23222a .. => .short23222a
  | .later23223 .. => .later23223
  | .income23224 .. => .income23224
  | .chapter232245 .. => .chapter232245
  | .balance23225 .. => .balance23225
  | .deferred23226 .. => .deferred23226

theorem firstBusinessYears_every_paragraph (x : StartingYears) :
    coveredRows (firstBusinessPlan x) (firstBusinessYearsCode x).words ∧
    consequence ⟨firstBusinessYearsCode x,some true,.firstBusinessYears x⟩ = .effect (.firstBusinessYears (decidePlan (firstBusinessPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def restorationYearsCode : RestorationCase → Code
  | .restart23281 .. => .restart23281
  | .revivor23282 .. => .revivor23282

theorem restorationYears_every_paragraph (x : RestorationCase) :
    coveredRows (restorationPlan x) (restorationYearsCode x).words ∧
    consequence ⟨restorationYearsCode x,some true,.restorationYears x⟩ = .effect (.restorationYears (decidePlan (restorationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def interestByChapterCode : InterestByChapter → Code
  | .bonds24272 .. => .bonds24272

theorem interestByChapter_every_paragraph (x : InterestByChapter) :
    coveredRows (interestByChapterPlan x) (interestByChapterCode x).words ∧
    consequence ⟨interestByChapterCode x,some true,.interestByChapter x⟩ = .effect (.interestByChapter (decidePlan (interestByChapterPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def insuranceStatementsCode : StatutoryInsurance → Code
  | .dividends24410 .. => .dividends24410
  | .costs24425 .. => .costs24425

theorem insuranceStatements_every_paragraph (x : StatutoryInsurance) :
    coveredRows (insuranceStatementsPlan x) (insuranceStatementsCode x).words ∧
    consequence ⟨insuranceStatementsCode x,some true,.insuranceStatements x⟩ = .effect (.insuranceStatements (decidePlan (insuranceStatementsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def lifeCarrierCode : LifeCarrierQuestions → Code
  | .levy801 .. => .levy801
  | .gross803 .. => .gross803
  | .deduct804 .. => .deduct804
  | .special805 .. => .special805
  | .holder808 .. => .holder808
  | .method811 .. => .method811
  | .split812 .. => .split812
  | .carrier816 .. => .carrier816

theorem lifeCarrier_every_paragraph (x : LifeCarrierQuestions) :
    coveredRows (lifeCarrierPlan x) (lifeCarrierCode x).words ∧
    consequence ⟨lifeCarrierCode x,some true,.lifeCarrier x⟩ = .effect (.lifeCarrier (decidePlan (lifeCarrierPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def insuranceReservesCode : ContractsAndReserves → Code
  | .reserves807 .. => .reserves807
  | .variable817 .. => .variable817
  | .guarantee817a .. => .guarantee817a
  | .assets818 .. => .assets818

theorem insuranceReserves_every_paragraph (x : ContractsAndReserves) :
    coveredRows (insuranceReservesPlan x) (insuranceReservesCode x).words ∧
    consequence ⟨insuranceReservesCode x,some true,.insuranceReserves x⟩ = .effect (.insuranceReserves (decidePlan (insuranceReservesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def crossBorderPremiumsCode : CrossBorderCarrierIssue → Code
  | .adjoining814 .. => .adjoining814
  | .foreignCredit841 .. => .foreignCredit841
  | .minimum842 .. => .minimum842
  | .calendar843 .. => .calendar843
  | .adjust845 .. => .adjust845
  | .capitalize848 .. => .capitalize848

theorem crossBorderPremiums_every_paragraph (x : CrossBorderCarrierIssue) :
    coveredRows (crossBorderPremiumsPlan x) (crossBorderPremiumsCode x).words ∧
    consequence ⟨crossBorderPremiumsCode x,some true,.crossBorderPremiums x⟩ = .effect (.crossBorderPremiums (decidePlan (crossBorderPremiumsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def nonlifeSchedulesCode : NonlifeScheduleIssue → Code
  | .group831 .. => .group831
  | .normal832 .. => .normal832
  | .surplus833 .. => .surplus833
  | .earnings834 .. => .earnings834
  | .counsel835 .. => .counsel835
  | .discount846 .. => .discount846

theorem nonlifeSchedules_every_paragraph (x : NonlifeScheduleIssue) :
    coveredRows (nonlifeSchedulesPlan x) (nonlifeSchedulesCode x).words ∧
    consequence ⟨nonlifeSchedulesCode x,some true,.nonlifeSchedules x⟩ = .effect (.nonlifeSchedules (decidePlan (nonlifeSchedulesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def internationalSourcesCode : SourceIssue → Code
  | .inside861 .. => .inside861
  | .outside862 .. => .outside862
  | .mixed863 .. => .mixed863
  | .presence864 .. => .presence864
  | .disposed865 .. => .disposed865

theorem internationalSources_every_paragraph (x : SourceIssue) :
    coveredRows (internationalSourcesPlan x) (internationalSourcesCode x).words ∧
    consequence ⟨internationalSourcesCode x,some true,.internationalSources x⟩ = .effect (.internationalSources (decidePlan (internationalSourcesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def overseasTaxPaymentCode : ForeignPaymentIssue → Code
  | .authorized901 .. => .authorized901
  | .replace903 .. => .replace903
  | .paidYear905 .. => .paidYear905
  | .deny908 .. => .deny908
  | .suspend909 .. => .suspend909
  | .operations999 .. => .operations999

theorem overseasTaxPayment_every_paragraph (x : ForeignPaymentIssue) :
    coveredRows (overseasTaxPaymentPlan x) (overseasTaxPaymentCode x).words ∧
    consequence ⟨overseasTaxPaymentCode x,some true,.overseasTaxPayment x⟩ = .effect (.overseasTaxPayment (decidePlan (overseasTaxPaymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignCeilingsCode : SeparateCreditIssues → Code
  | .ordinary904 .. => .ordinary904
  | .oil907 .. => .oil907

theorem foreignCeilings_every_paragraph (x : SeparateCreditIssues) :
    coveredRows (foreignCeilingsPlan x) (foreignCeilingsCode x).words ∧
    consequence ⟨foreignCeilingsCode x,some true,.foreignCeilings x⟩ = .effect (.foreignCeilings (decidePlan (foreignCeilingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignDutiesCode : ForeignCompanyDuties → Code
  | .br884 .. => .br884
  | .proclamation891 .. => .proclamation891
  | .state892 .. => .state892
  | .state24327 .. => .state24327
  | .relief894 .. => .relief894
  | .bank895 .. => .bank895
  | .rate896 .. => .rate896
  | .close898 .. => .close898

theorem foreignDuties_every_paragraph (x : ForeignCompanyDuties) :
    coveredRows (foreignDutiesPlan x) (foreignDutiesCode x).words ∧
    consequence ⟨foreignDutiesCode x,some true,.foreignDuties x⟩ = .effect (.foreignDuties (decidePlan (foreignDutiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def thriftRulesCode : BankIncomeCases → Code
  | .thrift593 .. => .thrift593
  | .aid597 .. => .aid597
  | .merger24322 .. => .merger24322

theorem thriftRules_every_paragraph (x : BankIncomeCases) :
    coveredRows (thriftRulesPlan x) (thriftRulesCode x).words ∧
    consequence ⟨thriftRulesCode x,some true,.thriftRules x⟩ = .effect (.thriftRules (decidePlan (thriftRulesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def resourcePairsCode : ResourceRightsIssues → Code
  | .property614 .. => .property614
  | .forestry631 .. => .forestry631
  | .production636 .. => .production636
  | .shelf638 .. => .shelf638
  | .resident17681 .. => .resident17681
  | .mine24831 .. => .mine24831

theorem resourcePairs_every_paragraph (x : ResourceRightsIssues) :
    coveredRows (resourcePairsPlan x) (resourcePairsCode x).words ∧
    consequence ⟨resourcePairsCode x,some true,.resourcePairs x⟩ = .effect (.resourcePairs (decidePlan (resourcePairsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def earningsAbroadCode : ForeignPayIssues → Code
  | .services911 .. => .services911
  | .foreign912 .. => .foreign912

theorem earningsAbroad_every_paragraph (x : ForeignPayIssues) :
    coveredRows (earningsAbroadPlan x) (earningsAbroadCode x).words ∧
    consequence ⟨earningsAbroadCode x,some true,.earningsAbroad x⟩ = .effect (.earningsAbroad (decidePlan (earningsAbroadPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def departingOwnersCode : LeavingTaxQuestions → Code
  | .former877 .. => .former877
  | .mark877A .. => .mark877A

theorem departingOwners_every_paragraph (x : LeavingTaxQuestions) :
    coveredRows (departingOwnersPlan x) (departingOwnersCode x).words ∧
    consequence ⟨departingOwnersCode x,some true,.departingOwners x⟩ = .effect (.departingOwners (decidePlan (departingOwnersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignOwnershipCode : ForeignOwnerIssues → Code
  | .shares951 .. => .shares951
  | .tested951A .. => .tested951A
  | .future951B .. => .future951B
  | .controlled957 .. => .controlled957
  | .chain958 .. => .chain958

theorem foreignOwnership_every_paragraph (x : ForeignOwnerIssues) :
    coveredRows (foreignOwnershipPlan x) (foreignOwnershipCode x).words ∧
    consequence ⟨foreignOwnershipCode x,some true,.foreignOwnership x⟩ = .effect (.foreignOwnership (decidePlan (foreignOwnershipPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def paidBeforeCode : EarlierForeignEarnings → Code
  | .quarterly956 .. => .quarterly956
  | .accounting959 .. => .accounting959
  | .foreignTax960 .. => .foreignTax960
  | .priorCost961 .. => .priorCost961
  | .individual962 .. => .individual962

theorem paidBefore_every_paragraph (x : EarlierForeignEarnings) :
    coveredRows (paidBeforePlan x) (paidBeforeCode x).words ∧
    consequence ⟨paidBeforeCode x,some true,.paidBefore x⟩ = .effect (.paidBefore (decidePlan (paidBeforePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def operatingDeficitsCode : RestrictedEarnings → Code
  | .qualified952 .. => .qualified952
  | .branch964 .. => .branch964
  | .growth970 .. => .growth970
  | .sales971 .. => .sales971

theorem operatingDeficits_every_paragraph (x : RestrictedEarnings) :
    coveredRows (operatingDeficitsPlan x) (operatingDeficitsCode x).words ∧
    consequence ⟨operatingDeficitsCode x,some true,.operatingDeficits x⟩ = .effect (.operatingDeficits (decidePlan (operatingDeficitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .dividends243 => interpretationOf library shareholderDividendsCode deductibleReceipts
      .shareholderDividends .shareholderDividends shareholderDividends_every_paragraph (.dividends243 (groupDividend false))
  | .disallowed24402 => interpretationOf library shareholderDividendsCode deductibleReceipts
      .shareholderDividends .shareholderDividends shareholderDividends_every_paragraph (.disallowed24402 TaxLaw.ReplacementLaw.invalidated)
  | .unitary25106 => interpretationOf library shareholderDividendsCode deductibleReceipts
      .shareholderDividends .shareholderDividends shareholderDividends_every_paragraph (.unitary25106 (laterMember false))
  | .dividend301 => interpretationOf library recipientPropertyCode stockholderPlan
      .recipientProperty .recipientProperty recipientProperty_every_paragraph (.dividend301 receivedBuilding)
  | .meaning317 => interpretationOf library recipientPropertyCode stockholderPlan
      .recipientProperty .recipientProperty recipientProperty_every_paragraph (.meaning317 receivedBuilding.route)
  | .substitute24452 => interpretationOf library recipientPropertyCode stockholderPlan
      .recipientProperty .recipientProperty recipientProperty_every_paragraph (.substitute24452 receivedBuilding)
  | .reit17324 => interpretationOf library recipientPropertyCode stockholderPlan
      .recipientProperty .recipientProperty recipientProperty_every_paragraph (.reit17324 greenBuilding)
  | .exchange302 => interpretationOf library redemptionExchangeCode exchangePlan302
      .redemptionExchange .redemptionExchange redemptionExchange_every_paragraph (.exchange302 (familyExit true true))
  | .notice17322 => interpretationOf library redemptionExchangeCode exchangePlan302
      .redemptionExchange .redemptionExchange redemptionExchange_every_paragraph (.notice17322 (familyExit true true))
  | .notice24453 => interpretationOf library redemptionExchangeCode exchangePlan302
      .redemptionExchange .redemptionExchange redemptionExchange_every_paragraph (.notice24453 (entityReentry true))
  | .death303 => interpretationOf library estateSharesCode estateStockPlan
      .estateShares .estateShares estateShares_every_paragraph (.death303 (reachesEstate 1 2))
  | .relationship304 => interpretationOf library relatedCompaniesCode relatedStockPlan
      .relatedCompanies .relatedCompanies relatedCompanies_every_paragraph (.relationship304 (crossSale 100).deal)
  | .foreign24454 => interpretationOf library relatedCompaniesCode relatedStockPlan
      .relatedCompanies .relatedCompanies relatedCompanies_every_paragraph (.foreign24454 (foreignReceipt304 24501))
  | .exchanged331 => interpretationOf library endingRecipientsCode endingRecipientPlan
      .endingRecipients .endingRecipients endingRecipients_every_paragraph (.exchanged331 liquidatingPersonalHolder)
  | .parent332 => interpretationOf library endingRecipientsCode endingRecipientPlan
      .endingRecipients .endingRecipients endingRecipients_every_paragraph (.parent332 (windingParent 8000))
  | .winding346 => interpretationOf library endingRecipientsCode endingRecipientPlan
      .endingRecipients .endingRecipients endingRecipients_every_paragraph (.winding346 restoredParent.dates)
  | .transition24461 => interpretationOf library endingRecipientsCode endingRecipientPlan
      .endingRecipients .endingRecipients endingRecipients_every_paragraph (.transition24461 closingHistory)
  | .district24473 => interpretationOf library endingRecipientsCode endingRecipientPlan
      .endingRecipients .endingRecipients endingRecipients_every_paragraph (.district24473 (districtReceipts 85000))
  | .receipt334 => interpretationOf library endingPropertiesCode terminalPropertyPlan
      .endingProperties .endingProperties endingProperties_every_paragraph (.receipt334 (pooledEnding 10001 0))
  | .realizes336 => interpretationOf library endingPropertiesCode terminalPropertyPlan
      .endingProperties .endingProperties endingProperties_every_paragraph (.realizes336 (.distributes (tracedLoss ⟨2023,4,1⟩ true)))
  | .protects337 => interpretationOf library endingPropertiesCode terminalPropertyPlan
      .endingProperties .endingProperties endingProperties_every_paragraph (.protects337 (debtToParent true))
  | .target338 => interpretationOf library purchasedCompaniesCode purchasedCompanyPlan
      .purchasedCompanies .purchasedCompanies purchasedCompanies_every_paragraph (.target338 (purchaseWithPriorLots true))
  | .choice244511 => interpretationOf library purchasedCompaniesCode purchasedCompanyPlan
      .purchasedCompanies .purchasedCompanies purchasedCompanies_every_paragraph (.choice244511 targetAfterRedemption)
  | .disallowed267A => interpretationOf library hybridDeductionsCode hybridDeductionPlan
      .hybridDeductions .hybridDeductions hybridDeductions_every_paragraph (.disallowed267A (groupRebate 2000) 0)
  | .state24428 => interpretationOf library hybridDeductionsCode hybridDeductionPlan
      .hybridDeductions .hybridDeductions hybridDeductions_every_paragraph (.state24428 (groupRebate 2000))
  | .stapled269B => interpretationOf library linkedOwnershipCode linkedGroupPlan
      .linkedOwnership .linkedOwnership linkedOwnership_every_paragraph (.stapled269B (linkedOwners 8000 5001) (some (finalDayVote 10)))
  | .california25105 => interpretationOf library linkedOwnershipCode linkedGroupPlan
      .linkedOwnership .linkedOwnership linkedOwnership_every_paragraph (.california25105 (linkedOwners 8000 5001) noOtherGroup)
  | .excess280G => interpretationOf library controlAwardsCode contingencyPlan
      .controlAwards .controlAwards controlAwards_every_paragraph (.excess280G (twoBonuses 102375) 1)
  | .excise4999 => interpretationOf library controlAwardsCode contingencyPlan
      .controlAwards .controlAwards controlAwards_every_paragraph (.excise4999 (twoBonuses 102375) 1)
  | .restriction243492 => interpretationOf library controlAwardsCode contingencyPlan
      .controlAwards .controlAwards controlAwards_every_paragraph (.restriction243492 (twoBonuses 102375) true)
  | .own23201 => interpretationOf library closingCreditsCode closingCreditsPlan
      .closingCredits .closingCredits closingCredits_every_paragraph (.own23201 creditWithinPeriod)
  | .transfers23202 => interpretationOf library closingCreditsCode closingCreditsPlan
      .closingCredits .closingCredits closingCredits_every_paragraph (.transfers23202 creditWithinPeriod)
  | .evidence23203 => interpretationOf library closingCreditsCode closingCreditsPlan
      .closingCredits .closingCredits closingCredits_every_paragraph (.evidence23203 creditWithinPeriod.info.self)
  | .time23204 => interpretationOf library closingCreditsCode closingCreditsPlan
      .closingCredits .closingCredits closingCredits_every_paragraph (.time23204 (claimInLastMonth 1))
  | .union23221 => interpretationOf library firstBusinessYearsCode firstBusinessPlan
      .firstBusinessYears .firstBusinessYears firstBusinessYears_every_paragraph (.union23221 ⟨2025,true,false⟩)
  | .first23222 => interpretationOf library firstBusinessYearsCode firstBusinessPlan
      .firstBusinessYears .firstBusinessYears firstBusinessYears_every_paragraph (.first23222 pre1972ShortYear)
  | .short23222a => interpretationOf library firstBusinessYearsCode firstBusinessPlan
      .firstBusinessYears .firstBusinessYears firstBusinessYears_every_paragraph (.short23222a pre1972ShortYear)
  | .later23223 => interpretationOf library firstBusinessYearsCode firstBusinessPlan
      .firstBusinessYears .firstBusinessYears firstBusinessYears_every_paragraph (.later23223 (TaxLaw.CompanyGroupLaw.smallFirstYear 1971 false false))
  | .income23224 => interpretationOf library firstBusinessYearsCode firstBusinessPlan
      .firstBusinessYears .firstBusinessYears firstBusinessYears_every_paragraph (.income23224 (TaxLaw.CompanyGroupLaw.smallFirstYear 1971 true false))
  | .chapter232245 => interpretationOf library firstBusinessYearsCode firstBusinessPlan
      .firstBusinessYears .firstBusinessYears firstBusinessYears_every_paragraph (.chapter232245 (TaxLaw.CompanyGroupLaw.smallFirstYear 2025 true false))
  | .balance23225 => interpretationOf library firstBusinessYearsCode firstBusinessPlan
      .firstBusinessYears .firstBusinessYears firstBusinessYears_every_paragraph (.balance23225 startupDeferred)
  | .deferred23226 => interpretationOf library firstBusinessYearsCode firstBusinessPlan
      .firstBusinessYears .firstBusinessYears firstBusinessYears_every_paragraph (.deferred23226 startupDeferred)
  | .restart23281 => interpretationOf library restorationYearsCode restorationPlan
      .restorationYears .restorationYears restorationYears_every_paragraph (.restart23281 (TaxLaw.CompanyGroupLaw.resumed 16))
  | .revivor23282 => interpretationOf library restorationYearsCode restorationPlan
      .restorationYears .restorationYears restorationYears_every_paragraph (.revivor23282 (restoredIn 2025 false))
  | .bonds24272 => interpretationOf library interestByChapterCode interestByChapterPlan
      .interestByChapter .interestByChapter interestByChapter_every_paragraph (.bonds24272 true mixedBonds)
  | .dividends24410 => interpretationOf library insuranceStatementsCode insuranceStatementsPlan
      .insuranceStatements .insuranceStatements insuranceStatements_every_paragraph (.dividends24410 (policyPayout 35000 8000))
  | .costs24425 => interpretationOf library insuranceStatementsCode insuranceStatementsPlan
      .insuranceStatements .insuranceStatements insuranceStatements_every_paragraph (.costs24425 (notesWithInsurer 999999) (groupLedger 2025 35000))
  | .levy801 => interpretationOf library lifeCarrierCode lifeCarrierPlan
      .lifeCarrier .lifeCarrier lifeCarrier_every_paragraph (.levy801 life2025)
  | .gross803 => interpretationOf library lifeCarrierCode lifeCarrierPlan
      .lifeCarrier .lifeCarrier lifeCarrier_every_paragraph (.gross803 grossLifeExample)
  | .deduct804 => interpretationOf library lifeCarrierCode lifeCarrierPlan
      .lifeCarrier .lifeCarrier lifeCarrier_every_paragraph (.deduct804 life2025)
  | .special805 => interpretationOf library lifeCarrierCode lifeCarrierPlan
      .lifeCarrier .lifeCarrier lifeCarrier_every_paragraph (.special805 {life2025 with eligibleOrdinaryGifts := 100000,interestOn807Items := 8000})
  | .holder808 => interpretationOf library lifeCarrierCode lifeCarrierPlan
      .lifeCarrier .lifeCarrier lifeCarrier_every_paragraph (.holder808 (changedHolder true))
  | .method811 => interpretationOf library lifeCarrierCode lifeCarrierPlan
      .lifeCarrier .lifeCarrier lifeCarrier_every_paragraph (.method811 lifeInterestMethod)
  | .split812 => interpretationOf library lifeCarrierCode lifeCarrierPlan
      .lifeCarrier .lifeCarrier lifeCarrier_every_paragraph (.split812 2025)
  | .carrier816 => interpretationOf library lifeCarrierCode lifeCarrierPlan
      .lifeCarrier .lifeCarrier lifeCarrier_every_paragraph (.carrier816 (ordinaryLifeStatus 41))
  | .reserves807 => interpretationOf library insuranceReservesCode insuranceReservesPlan
      .insuranceReserves .insuranceReserves insuranceReserves_every_paragraph (.reserves807 (reserveExample true))
  | .variable817 => interpretationOf library insuranceReservesCode insuranceReservesPlan
      .insuranceReserves .insuranceReserves insuranceReserves_every_paragraph (.variable817 (treasuryPolicy 90000))
  | .guarantee817a => interpretationOf library insuranceReservesCode insuranceReservesPlan
      .insuranceReserves .insuranceReserves insuranceReserves_every_paragraph (.guarantee817a guaranteedAnnuity)
  | .assets818 => interpretationOf library insuranceReservesCode insuranceReservesPlan
      .insuranceReserves .insuranceReserves insuranceReserves_every_paragraph (.assets818 specialLifeAsset)
  | .adjoining814 => interpretationOf library crossBorderPremiumsCode crossBorderPremiumsPlan
      .crossBorderPremiums .crossBorderPremiums crossBorderPremiums_every_paragraph (.adjoining814 (adjoiningCompany true))
  | .foreignCredit841 => interpretationOf library crossBorderPremiumsCode crossBorderPremiumsPlan
      .crossBorderPremiums .crossBorderPremiums crossBorderPremiums_every_paragraph (.foreignCredit841 ⟨true,true,125000,20000,15000,9000⟩)
  | .minimum842 => interpretationOf library crossBorderPremiumsCode crossBorderPremiumsPlan
      .crossBorderPremiums .crossBorderPremiums crossBorderPremiums_every_paragraph (.minimum842 (foreignCarrier2025 false))
  | .calendar843 => interpretationOf library crossBorderPremiumsCode crossBorderPremiumsPlan
      .crossBorderPremiums .crossBorderPremiums crossBorderPremiums_every_paragraph (.calendar843 (some ⟨2025,9,30⟩))
  | .adjust845 => interpretationOf library crossBorderPremiumsCode crossBorderPremiumsPlan
      .crossBorderPremiums .crossBorderPremiums crossBorderPremiums_every_paragraph (.adjust845 (true,true,false))
  | .capitalize848 => interpretationOf library crossBorderPremiumsCode crossBorderPremiumsPlan
      .crossBorderPremiums .crossBorderPremiums crossBorderPremiums_every_paragraph (.capitalize848 policyCostExample)
  | .group831 => interpretationOf library nonlifeSchedulesCode nonlifeSchedulesPlan
      .nonlifeSchedules .nonlifeSchedules nonlifeSchedules_every_paragraph (.group831 (TaxLaw.Insurers.propertyExample 2850000 true 200,[true,false]))
  | .normal832 => interpretationOf library nonlifeSchedulesCode nonlifeSchedulesPlan
      .nonlifeSchedules .nonlifeSchedules nonlifeSchedules_every_paragraph (.normal832 pcStatement)
  | .surplus833 => interpretationOf library nonlifeSchedulesCode nonlifeSchedulesPlan
      .nonlifeSchedules .nonlifeSchedules nonlifeSchedules_every_paragraph (.surplus833 (annualBlueExample 8500))
  | .earnings834 => interpretationOf library nonlifeSchedulesCode nonlifeSchedulesPlan
      .nonlifeSchedules .nonlifeSchedules nonlifeSchedules_every_paragraph (.earnings834 lossPaymentSale)
  | .counsel835 => interpretationOf library nonlifeSchedulesCode nonlifeSchedulesPlan
      .nonlifeSchedules .nonlifeSchedules nonlifeSchedules_every_paragraph (.counsel835 attorneyAdjustment)
  | .discount846 => interpretationOf library nonlifeSchedulesCode nonlifeSchedulesPlan
      .nonlifeSchedules .nonlifeSchedules nonlifeSchedules_every_paragraph (.discount846 compensationLedger)
  | .inside861 => interpretationOf library internationalSourcesCode internationalSourcesPlan
      .internationalSources .internationalSources internationalSources_every_paragraph (.inside861 (allocatedDividend 25))
  | .outside862 => interpretationOf library internationalSourcesCode internationalSourcesPlan
      .internationalSources .internationalSources internationalSources_every_paragraph (.outside862 (allocatedDividend 25))
  | .mixed863 => interpretationOf library internationalSourcesCode internationalSourcesPlan
      .internationalSources .internationalSources internationalSources_every_paragraph (.mixed863 (madeAbroad 20))
  | .presence864 => interpretationOf library internationalSourcesCode internationalSourcesPlan
      .internationalSources .internationalSources internationalSources_every_paragraph (.presence864 (internationalDeductions 50000))
  | .disposed865 => interpretationOf library internationalSourcesCode internationalSourcesPlan
      .internationalSources .internationalSources internationalSources_every_paragraph (.disposed865 soldFactoryMachine)
  | .authorized901 => interpretationOf library overseasTaxPaymentCode overseasTaxPaymentPlan
      .overseasTaxPayment .overseasTaxPayment overseasTaxPayment_every_paragraph (.authorized901 (overseasLevy true))
  | .replace903 => interpretationOf library overseasTaxPaymentCode overseasTaxPaymentPlan
      .overseasTaxPayment .overseasTaxPayment overseasTaxPayment_every_paragraph (.replace903 substituteLevy)
  | .paidYear905 => interpretationOf library overseasTaxPaymentCode overseasTaxPaymentPlan
      .overseasTaxPayment .overseasTaxPayment overseasTaxPayment_every_paragraph (.paidYear905 settledRefund)
  | .deny908 => interpretationOf library overseasTaxPaymentCode overseasTaxPaymentPlan
      .overseasTaxPayment .overseasTaxPayment overseasTaxPayment_every_paragraph (.deny908 (reportedAgreement true))
  | .suspend909 => interpretationOf library overseasTaxPaymentCode overseasTaxPaymentPlan
      .overseasTaxPayment .overseasTaxPayment overseasTaxPayment_every_paragraph (.suspend909 (minoritySplitter 1000))
  | .operations999 => interpretationOf library overseasTaxPaymentCode overseasTaxPaymentPlan
      .overseasTaxPayment .overseasTaxPayment overseasTaxPayment_every_paragraph (.operations999 (reportedAgreement true))
  | .ordinary904 => interpretationOf library foreignCeilingsCode foreignCeilingsPlan
      .foreignCeilings .foreignCeilings foreignCeilings_every_paragraph (.ordinary904 (redirectedCredit 10000))
  | .oil907 => interpretationOf library foreignCeilingsCode foreignCeilingsPlan
      .foreignCeilings .foreignCeilings foreignCeilings_every_paragraph (.oil907 (pumpingYear 8800))
  | .br884 => interpretationOf library foreignDutiesCode foreignDutiesPlan
      .foreignDuties .foreignDuties foreignDuties_every_paragraph (.br884 (foreignBranchBalance 4999))
  | .proclamation891 => interpretationOf library foreignDutiesCode foreignDutiesPlan
      .foreignDuties .foreignDuties foreignDuties_every_paragraph (.proclamation891 discriminatorySample)
  | .state892 => interpretationOf library foreignDutiesCode foreignDutiesPlan
      .foreignDuties .foreignDuties foreignDuties_every_paragraph (.state892 (publicPayment 5000 true false))
  | .state24327 => interpretationOf library foreignDutiesCode foreignDutiesPlan
      .foreignDuties .foreignDuties foreignDuties_every_paragraph (.state24327 (publicPayment 5000 true false))
  | .relief894 => interpretationOf library foreignDutiesCode foreignDutiesPlan
      .foreignDuties .foreignDuties foreignDuties_every_paragraph (.relief894 (dividendThroughPartnership false))
  | .bank895 => interpretationOf library foreignDutiesCode foreignDutiesPlan
      .foreignDuties .foreignDuties foreignDuties_every_paragraph (.bank895 ⟨true,true,false,false,6000⟩)
  | .rate896 => interpretationOf library foreignDutiesCode foreignDutiesPlan
      .foreignDuties .foreignDuties foreignDuties_every_paragraph (.rate896 (paritySample ⟨2024,12,31⟩ ⟨2024,12,1⟩))
  | .close898 => interpretationOf library foreignDutiesCode foreignDutiesPlan
      .foreignDuties .foreignDuties foreignDuties_every_paragraph (.close898 (christmasClosing 2025 5001))
  | .thrift593 => interpretationOf library thriftRulesCode thriftRulesPlan
      .thriftRules .thriftRules thriftRules_every_paragraph (.thrift593 (savingsPayout true))
  | .aid597 => interpretationOf library thriftRulesCode thriftRulesPlan
      .thriftRules .thriftRules thriftRules_every_paragraph (.aid597 fdicAssistance)
  | .merger24322 => interpretationOf library thriftRulesCode thriftRulesPlan
      .thriftRules .thriftRules thriftRules_every_paragraph (.merger24322 (historicalMerger ⟨1988,12,31⟩))
  | .property614 => interpretationOf library resourcePairsCode resourcePairsPlan
      .resourcePairs .resourcePairs resourcePairs_every_paragraph (.property614 (mineElection true))
  | .forestry631 => interpretationOf library resourcePairsCode resourcePairsPlan
      .resourcePairs .resourcePairs resourcePairs_every_paragraph (.forestry631 (harvestEvergreen 16))
  | .production636 => interpretationOf library resourcePairsCode resourcePairsPlan
      .resourcePairs .resourcePairs resourcePairs_every_paragraph (.production636 ⟨.carved true 17500,20000,true⟩)
  | .shelf638 => interpretationOf library resourcePairsCode resourcePairsPlan
      .resourcePairs .resourcePairs resourcePairs_every_paragraph (.shelf638 ⟨⟨true,true,true,true,true⟩,false,60000⟩)
  | .resident17681 => interpretationOf library resourcePairsCode resourcePairsPlan
      .resourcePairs .resourcePairs resourcePairs_every_paragraph (.resident17681 {(neighboringPits true).first with corporate291 := false})
  | .mine24831 => interpretationOf library resourcePairsCode resourcePairsPlan
      .resourcePairs .resourcePairs resourcePairs_every_paragraph (.mine24831 (neighboringPits true).first)
  | .services911 => interpretationOf library earningsAbroadCode earningsAbroadPlan
      .earningsAbroad .earningsAbroad earningsAbroad_every_paragraph (.services911 (costAndPay 330))
  | .foreign912 => interpretationOf library earningsAbroadCode earningsAbroadPlan
      .earningsAbroad .earningsAbroad earningsAbroad_every_paragraph (.foreign912 volunteerPay)
  | .former877 => interpretationOf library departingOwnersCode departingOwnersPlan
      .departingOwners .departingOwners departingOwners_every_paragraph (.former877 (formerEquityGain false))
  | .mark877A => interpretationOf library departingOwnersCode departingOwnersPlan
      .departingOwners .departingOwners departingOwners_every_paragraph (.mark877A (departingInvestor false))
  | .shares951 => interpretationOf library foreignOwnershipCode foreignOwnershipPlan
      .foreignOwnership .foreignOwnership foreignOwnership_every_paragraph (.shares951 (acquiredForeignShares 29))
  | .tested951A => interpretationOf library foreignOwnershipCode foreignOwnershipPlan
      .foreignOwnership .foreignOwnership foreignOwnership_every_paragraph (.tested951A twoTestedFirms)
  | .future951B => interpretationOf library foreignOwnershipCode foreignOwnershipPlan
      .foreignOwnership .foreignOwnership foreignOwnership_every_paragraph (.future951B (commonForeignParent 2025))
  | .controlled957 => interpretationOf library foreignOwnershipCode foreignOwnershipPlan
      .foreignOwnership .foreignOwnership foreignOwnership_every_paragraph (.controlled957 (islandShareholder 50))
  | .chain958 => interpretationOf library foreignOwnershipCode foreignOwnershipPlan
      .foreignOwnership .foreignOwnership foreignOwnership_every_paragraph (.chain958 (commonForeignParent 2025))
  | .quarterly956 => interpretationOf library paidBeforeCode paidBeforePlan
      .paidBefore .paidBefore paidBefore_every_paragraph (.quarterly956 (onSecuredDebt true))
  | .accounting959 => interpretationOf library paidBeforeCode paidBeforePlan
      .paidBefore .paidBefore paidBefore_every_paragraph (.accounting959 dividendInstead)
  | .foreignTax960 => interpretationOf library paidBeforeCode paidBeforePlan
      .paidBefore .paidBefore paidBefore_every_paragraph (.foreignTax960 (releasingTestedIncome 29))
  | .priorCost961 => interpretationOf library paidBeforeCode paidBeforePlan
      .paidBefore .paidBefore paidBefore_every_paragraph (.priorCost961 (reducedForLossOnly 80000))
  | .individual962 => interpretationOf library paidBeforeCode paidBeforePlan
      .paidBefore .paidBefore paidBefore_every_paragraph (.individual962 (TaxLaw.Overseas.chooseTax 14000))
  | .qualified952 => interpretationOf library operatingDeficitsCode operatingDeficitsPlan
      .operatingDeficits .operatingDeficits operatingDeficits_every_paragraph (.qualified952 (sameCountrySales true))
  | .branch964 => interpretationOf library operatingDeficitsCode operatingDeficitsPlan
      .operatingDeficits .operatingDeficits operatingDeficits_every_paragraph (.branch964 (secondaryStockSale true))
  | .growth970 => interpretationOf library operatingDeficitsCode operatingDeficitsPlan
      .operatingDeficits .operatingDeficits operatingDeficits_every_paragraph (.growth970 (overseasMachinery 100))
  | .sales971 => interpretationOf library operatingDeficitsCode operatingDeficitsPlan
      .operatingDeficits .operatingDeficits operatingDeficits_every_paragraph (.sales971 (overseasMachinery 101))

def catalog : List Code := [
  .dividends243, .disallowed24402, .unitary25106, .dividend301, .meaning317,
  .substitute24452, .reit17324, .exchange302, .notice17322, .notice24453,
  .death303, .relationship304, .foreign24454, .exchanged331, .parent332,
  .winding346, .transition24461, .district24473, .receipt334, .realizes336,
  .protects337, .target338, .choice244511, .disallowed267A, .state24428,
  .stapled269B, .california25105, .excess280G, .excise4999, .restriction243492,
  .own23201, .transfers23202, .evidence23203, .time23204, .union23221,
  .first23222, .short23222a, .later23223, .income23224, .chapter232245,
  .balance23225, .deferred23226, .restart23281, .revivor23282, .bonds24272,
  .dividends24410, .costs24425, .levy801, .gross803, .deduct804,
  .special805, .holder808, .method811, .split812, .carrier816,
  .reserves807, .variable817, .guarantee817a, .assets818, .adjoining814,
  .foreignCredit841, .minimum842, .calendar843, .adjust845, .capitalize848,
  .group831, .normal832, .surplus833, .earnings834, .counsel835,
  .discount846, .inside861, .outside862, .mixed863, .presence864,
  .disposed865, .authorized901, .replace903, .paidYear905, .deny908,
  .suspend909, .operations999, .ordinary904, .oil907, .br884,
  .proclamation891, .state892, .state24327, .relief894, .bank895,
  .rate896, .close898, .thrift593, .aid597, .merger24322,
  .property614, .forestry631, .production636, .shelf638, .resident17681,
  .mine24831, .services911, .foreign912, .former877, .mark877A,
  .shares951, .tested951A, .future951B, .controlled957, .chain958,
  .quarterly956, .accounting959, .foreignTax960, .priorCost961, .individual962,
  .qualified952, .branch964, .growth970, .sales971]
end TaxLaw.CorporateEarningsShareholderDividendsLaw

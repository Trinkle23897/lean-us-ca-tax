import TaxLaw.CorporateEarningsRules
namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def additionalTaxesCode : SurtaxQuestion → Code
  | .accumulatedCharge .. => .accumulatedCharge
  | .within532 .. => .within532
  | .purposeEvidence .. => .purposeEvidence
  | .burden534 .. => .burden534
  | .shortAccumulation .. => .shortAccumulation
  | .needs537 .. => .needs537
  | .holdingCharge .. => .holdingCharge
  | .shortHolding .. => .shortHolding

theorem additionalTaxes_every_paragraph (x : SurtaxQuestion) :
    coveredRows (surtaxPlan x) (additionalTaxesCode x).words ∧
    consequence ⟨additionalTaxesCode x,some true,.additionalTaxes x⟩ = .effect (.additionalTaxes (decidePlan (surtaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def paidDividendsCode : DividendQuestion → Code
  | .total561 .. => .total561
  | .permitted562 .. => .permitted562
  | .following563 .. => .following563
  | .carry564 .. => .carry564
  | .consent565 .. => .consent565

theorem paidDividends_every_paragraph (x : DividendQuestion) :
    coveredRows (dividendsPlan x) (paidDividendsCode x).words ∧
    consequence ⟨paidDividendsCode x,some true,.paidDividends x⟩ = .effect (.paidDividends (decidePlan (dividendsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deficiencyDividendsCode : ClaimQuestion → Code
  | .relief547 .. => .relief547

theorem deficiencyDividends_every_paragraph (x : ClaimQuestion) :
    coveredRows (claimPlan x) (deficiencyDividendsCode x).words ∧
    consequence ⟨deficiencyDividendsCode x,some true,.deficiencyDividends x⟩ = .effect (.deficiencyDividends (decidePlan (claimPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyBasesCode : CompanyBases → Code
  | .taxable535 .. => .taxable535
  | .taxable545 .. => .taxable545

theorem companyBases_every_paragraph (x : CompanyBases) :
    coveredRows (companyBasesPlan x) (companyBasesCode x).words ∧
    consequence ⟨companyBasesCode x,some true,.companyBases x⟩ = .effect (.companyBases (decidePlan (companyBasesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def holdingCharacterCode : CharacterQuestion → Code
  | .character543 .. => .character543

theorem holdingCharacter_every_paragraph (x : CharacterQuestion) :
    coveredRows (incomeCharacterPlan x) (holdingCharacterCode x).words ∧
    consequence ⟨holdingCharacterCode x,some true,.holdingCharacter x⟩ = .effect (.holdingCharacter (decidePlan (incomeCharacterPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def corporateDRDCode : DividendReceived → Code
  | .source245 .. => .source245
  | .abroad245a .. => .abroad245a
  | .allowed246 .. => .allowed246
  | .funded246a .. => .funded246a

theorem corporateDRD_every_paragraph (x : DividendReceived) :
    coveredRows (receivedPlan x) (corporateDRDCode x).words ∧
    consequence ⟨corporateDRDCode x,some true,.corporateDRD x⟩ = .effect (.corporateDRD (decidePlan (receivedPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyAllowancesCode : SpecialAllowance → Code
  | .trust247 .. => .trust247
  | .export250 .. => .export250

theorem companyAllowances_every_paragraph (x : SpecialAllowance) :
    coveredRows (specialAllowancePlan x) (companyAllowancesCode x).words ∧
    consequence ⟨companyAllowancesCode x,some true,.companyAllowances x⟩ = .effect (.companyAllowances (decidePlan (specialAllowancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def waterInvestmentCode : WaterQuestion → Code
  | .offsets24344 .. => .offsets24344
  | .receipts24411 .. => .receipts24411

theorem waterInvestment_every_paragraph (x : WaterQuestion) :
    coveredRows (waterPlan x) (waterInvestmentCode x).words ∧
    consequence ⟨waterInvestmentCode x,some true,.waterInvestment x⟩ = .effect (.waterInvestment (decidePlan (waterPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stockEntitlementsCode : StockDistribution → Code
  | .stock305 .. => .stock305
  | .preferred306 .. => .preferred306
  | .rights307 .. => .rights307
  | .source24456 .. => .source24456

theorem stockEntitlements_every_paragraph (x : StockDistribution) :
    coveredRows (stockPayoutPlan x) (stockEntitlementsCode x).words ∧
    consequence ⟨stockEntitlementsCode x,some true,.stockEntitlements x⟩ = .effect (.stockEntitlements (decidePlan (stockPayoutPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def profitsAndPayoutCode : DistributingCompany → Code
  | .asset311 .. => .asset311
  | .profits312 .. => .profits312
  | .character316 .. => .character316
  | .green24457 .. => .green24457

theorem profitsAndPayout_every_paragraph (x : DistributingCompany) :
    coveredRows (companyProfitPlan x) (profitsAndPayoutCode x).words ∧
    consequence ⟨profitsAndPayoutCode x,some true,.profitsAndPayout x⟩ = .effect (.profitsAndPayout (decidePlan (companyProfitPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def payoutAdoptionCode : AdoptionCase → Code
  | .individual17321 .. => .individual17321
  | .company24451 .. => .company24451

theorem payoutAdoption_every_paragraph (x : AdoptionCase) :
    coveredRows (payoutConformityPlan x) (payoutAdoptionCode x).words ∧
    consequence ⟨payoutAdoptionCode x,some true,.payoutAdoption x⟩ = .effect (.payoutAdoption (decidePlan (payoutConformityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def debtCharacterCode : CharacterCase → Code
  | .debt385 .. => .debt385

theorem debtCharacter_every_paragraph (x : CharacterCase) :
    coveredRows (issueCharacterPlan x) (debtCharacterCode x).words ∧
    consequence ⟨debtCharacterCode x,some true,.debtCharacter x⟩ = .effect (.debtCharacter (decidePlan (issueCharacterPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def overseasContributionsCode : OffshoreCase → Code
  | .foreign367 .. => .foreign367
  | .individual173211 .. => .individual173211
  | .corporation244541 .. => .corporation244541

theorem overseasContributions_every_paragraph (x : OffshoreCase) :
    coveredRows (foreignTransferPlan x) (overseasContributionsCode x).words ∧
    consequence ⟨overseasContributionsCode x,some true,.overseasContributions x⟩ = .effect (.overseasContributions (decidePlan (foreignTransferPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foundersExchangeCode : FormationCase → Code
  | .issue351 .. => .issue351

theorem foundersExchange_every_paragraph (x : FormationCase) :
    coveredRows (controlledIssuePlan x) (foundersExchangeCode x).words ∧
    consequence ⟨foundersExchangeCode x,some true,.foundersExchange x⟩ = .effect (.foundersExchange (decidePlan (controlledIssuePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exchangedBasisCode : CarryCase → Code
  | .owner358 .. => .owner358
  | .issuer362 .. => .issuer362

theorem exchangedBasis_every_paragraph (x : CarryCase) :
    coveredRows (exchangedBasisPlan x) (exchangedBasisCode x).words ∧
    consequence ⟨exchangedBasisCode x,some true,.exchangedBasis x⟩ = .effect (.exchangedBasis (decidePlan (exchangedBasisPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def reorganizationReceiptsCode : PlanReceiptQuestion → Code
  | .shareholder354 .. => .shareholder354
  | .extra356 .. => .extra356
  | .corporation361 .. => .corporation361

theorem reorganizationReceipts_every_paragraph (x : PlanReceiptQuestion) :
    coveredRows (mixedReceiptPlan x) (reorganizationReceiptsCode x).words ∧
    consequence ⟨reorganizationReceiptsCode x,some true,.reorganizationReceipts x⟩ = .effect (.reorganizationReceipts (decidePlan (mixedReceiptPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def divisionAndAcquisitionCode : SpinCase → Code
  | .divide355 .. => .divide355

theorem divisionAndAcquisition_every_paragraph (x : SpinCase) :
    coveredRows (controlledDistribution x) (divisionAndAcquisitionCode x).words ∧
    consequence ⟨divisionAndAcquisitionCode x,some true,.divisionAndAcquisition x⟩ = .effect (.divisionAndAcquisition (decidePlan (controlledDistribution x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateInsurerCode : InsurerQuestion → Code
  | .deemed24455 .. => .deemed24455
  | .transfer24465 .. => .transfer24465

theorem stateInsurer_every_paragraph (x : InsurerQuestion) :
    coveredRows (insurerPlan x) (stateInsurerCode x).words ∧
    consequence ⟨stateInsurerCode x,some true,.stateInsurer x⟩ = .effect (.stateInsurer (decidePlan (insurerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def holdingsAndGroupCode : CloselyHeldCase → Code
  | .grouped542 .. => .grouped542
  | .traced544 .. => .traced544

theorem holdingsAndGroup_every_paragraph (x : CloselyHeldCase) :
    coveredRows (closeCompanyPlan x) (holdingsAndGroupCode x).words ∧
    consequence ⟨holdingsAndGroupCode x,some true,.holdingsAndGroup x⟩ = .effect (.holdingsAndGroup (decidePlan (closeCompanyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyBusinessTestsCode : BusinessPresence → Code
  | .nexus23101 .. => .nexus23101
  | .purchasing231015 .. => .purchasing231015
  | .shares23102 .. => .shares23102
  | .convention23104 .. => .convention23104
  | .duration23113 .. => .duration23113
  | .dormant23114 .. => .dormant23114

theorem companyBusinessTests_every_paragraph (x : BusinessPresence) :
    coveredRows (businessPresencePlan x) (companyBusinessTestsCode x).words ∧
    consequence ⟨companyBusinessTestsCode x,some true,.companyBusinessTests x⟩ = .effect (.companyBusinessTests (decidePlan (businessPresencePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyAnnualFloorCode : MinimumQuestionCA → Code
  | .minimum23153 .. => .minimum23153
  | .relief23156 .. => .relief23156

theorem companyAnnualFloor_every_paragraph (x : MinimumQuestionCA) :
    coveredRows (minimumForCompanyPlan x) (companyAnnualFloorCode x).words ∧
    consequence ⟨companyAnnualFloorCode x,some true,.companyAnnualFloor x⟩ = .effect (.companyAnnualFloor (decidePlan (minimumForCompanyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualIssuerRatesCode : IssuerPeriodCase → Code
  | .rate11 .. => .rate11
  | .company23151 .. => .company23151
  | .start231511 .. => .start231511
  | .leave231512 .. => .leave231512
  | .bank23181 .. => .bank23181
  | .financing23183 .. => .financing23183
  | .start231831 .. => .start231831
  | .leave231832 .. => .leave231832
  | .rate23186 .. => .rate23186
  | .source23501 .. => .source23501
  | .move23504 .. => .move23504

theorem annualIssuerRates_every_paragraph (x : IssuerPeriodCase) :
    coveredRows (issuerPeriodPlan x) (annualIssuerRatesCode x).words ∧
    consequence ⟨annualIssuerRatesCode x,some true,.annualIssuerRates x⟩ = .effect (.annualIssuerRates (decidePlan (issuerPeriodPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def issuerClosingCreditsCode : IssuerEndCase → Code
  | .levy23154 .. => .levy23154
  | .posting23155 .. => .posting23155
  | .retained23182 .. => .retained23182
  | .receipt23187 .. => .receipt23187
  | .posting23188 .. => .posting23188
  | .offset23503 .. => .offset23503
  | .filed23331 .. => .filed23331
  | .final23332 .. => .final23332
  | .finance233325 .. => .finance233325
  | .pending23333 .. => .pending23333
  | .help23335 .. => .help23335

theorem issuerClosingCredits_every_paragraph (x : IssuerEndCase) :
    coveredRows (closeAndCreditsPlan x) (issuerClosingCreditsCode x).words ∧
    consequence ⟨issuerClosingCreditsCode x,some true,.issuerClosingCredits x⟩ = .effect (.issuerClosingCredits (decidePlan (closeAndCreditsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyEstimateRefundCode : AdjustmentCase → Code
  | .early6425 .. => .early6425

theorem companyEstimateRefund_every_paragraph (x : AdjustmentCase) :
    coveredRows (adjustmentDayPlan x) (companyEstimateRefundCode x).words ∧
    consequence ⟨companyEstimateRefundCode x,some true,.companyEstimateRefund x⟩ = .effect (.companyEstimateRefund (decidePlan (adjustmentDayPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateCompanyEstimatesCode : StateEstimateCase → Code
  | .bank19021 .. => .bank19021
  | .amount19023 .. => .amount19023
  | .dates19025 .. => .dates19025
  | .revise19026 .. => .revise19026
  | .initial19027 .. => .initial19027
  | .penalty19150 .. => .penalty19150

theorem stateCompanyEstimates_every_paragraph (x : StateEstimateCase) :
    coveredRows (stateEstimatePlan x) (stateCompanyEstimatesCode x).words ∧
    consequence ⟨stateCompanyEstimatesCode x,some true,.stateCompanyEstimates x⟩ = .effect (.stateCompanyEstimates (decidePlan (stateEstimatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def corporateFederalRiskCode : FederalAdvanceCase → Code
  | .underpaid6655 .. => .underpaid6655

theorem corporateFederalRisk_every_paragraph (x : FederalAdvanceCase) :
    coveredRows (federalEstimateRiskPlan x) (corporateFederalRiskCode x).words ∧
    consequence ⟨corporateFederalRiskCode x,some true,.corporateFederalRisk x⟩ = .effect (.corporateFederalRisk (decidePlan (federalEstimateRiskPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyEstimateRiskCode : FTBPaymentCase → Code
  | .addition19142 .. => .addition19142
  | .measured19144 .. => .measured19144
  | .cutoff19145 .. => .cutoff19145
  | .safe19147 .. => .safe19147
  | .seasonal19148 .. => .seasonal19148
  | .limited19149 .. => .limited19149
  | .revoked19151 .. => .revoked19151

theorem companyEstimateRisk_every_paragraph (x : FTBPaymentCase) :
    coveredRows (stateRiskPlan x) (companyEstimateRiskCode x).words ∧
    consequence ⟨companyEstimateRiskCode x,some true,.companyEstimateRisk x⟩ = .effect (.companyEstimateRisk (decidePlan (stateRiskPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mergerDefinitionsCode : TransferRouteCase → Code
  | .liens357 .. => .liens357
  | .forms368 .. => .forms368
  | .borrowed23251 .. => .borrowed23251

theorem mergerDefinitions_every_paragraph (x : TransferRouteCase) :
    coveredRows (mergerDefinitionPlan x) (mergerDefinitionsCode x).words ∧
    consequence ⟨mergerDefinitionsCode x,some true,.mergerDefinitions x⟩ = .effect (.mergerDefinitions (decidePlan (mergerDefinitionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def predecessorItemsCode : SuccessionCase → Code
  | .predecessor381 .. => .predecessor381
  | .transferYear23253 .. => .transferYear23253
  | .substituted24471 .. => .substituted24471
  | .blocked244715 .. => .blocked244715
  | .blocked173225 .. => .blocked173225

theorem predecessorItems_every_paragraph (x : SuccessionCase) :
    coveredRows (predecessorPlan x) (predecessorItemsCode x).words ∧
    consequence ⟨predecessorItemsCode x,some true,.predecessorItems x⟩ = .effect (.predecessorItems (decidePlan (predecessorPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def changesAndLossesCode : LossChangeQuestion → Code
  | .limited382 .. => .limited382
  | .california24459 .. => .california24459
  | .california17323 .. => .california17323
  | .bank24458 .. => .bank24458
  | .discharge24472 .. => .discharge24472

theorem changesAndLosses_every_paragraph (x : LossChangeQuestion) :
    coveredRows (annualChangePlan x) (changesAndLossesCode x).words ∧
    consequence ⟨changesAndLossesCode x,some true,.changesAndLosses x⟩ = .effect (.changesAndLosses (decidePlan (annualChangePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def limitedCreditsAndGainsCode : OtherCarryQuestion → Code
  | .excess383 .. => .excess383
  | .crossed384 .. => .crossed384
  | .local24481 .. => .local24481

theorem limitedCreditsAndGains_every_paragraph (x : OtherCarryQuestion) :
    coveredRows (restrictedAttributesPlan x) (limitedCreditsAndGainsCode x).words ∧
    consequence ⟨limitedCreditsAndGainsCode x,some true,.limitedCreditsAndGains x⟩ = .effect (.limitedCreditsAndGains (decidePlan (restrictedAttributesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyChargesCode : CorporateCharges → Code
  | .organizationUS .. => .organizationUS
  | .conversionUS .. => .conversionUS
  | .organizationCA .. => .organizationCA
  | .definitionCA .. => .definitionCA
  | .electionCA .. => .electionCA
  | .conversionCA .. => .conversionCA

theorem companyCharges_every_paragraph (x : CorporateCharges) :
    coveredRows (chargesPlan x) (companyChargesCode x).words ∧
    consequence ⟨companyChargesCode x,some true,.companyCharges x⟩ = .effect (.companyCharges (decidePlan (chargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def shareholderAttributionCode : AttributionTopic → Code
  | .constructive .. => .constructive

theorem shareholderAttribution_every_paragraph (x : AttributionTopic) :
    coveredRows (attributionPlan x) (shareholderAttributionCode x).words ∧
    consequence ⟨shareholderAttributionCode x,some true,.shareholderAttribution x⟩ = .effect (.shareholderAttribution (decidePlan (attributionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .accumulatedCharge => interpretationOf library additionalTaxesCode surtaxPlan
      .additionalTaxes .additionalTaxes additionalTaxes_every_paragraph (.accumulatedCharge surplusFirm 89170)
  | .within532 => interpretationOf library additionalTaxesCode surtaxPlan
      .additionalTaxes .additionalTaxes additionalTaxes_every_paragraph (.within532 surplusFirm)
  | .purposeEvidence => interpretationOf library additionalTaxesCode surtaxPlan
      .additionalTaxes .additionalTaxes additionalTaxes_every_paragraph (.purposeEvidence surplusFirm)
  | .burden534 => interpretationOf library additionalTaxesCode surtaxPlan
      .additionalTaxes .additionalTaxes additionalTaxes_every_paragraph (.burden534 statementGround)
  | .shortAccumulation => interpretationOf library additionalTaxesCode surtaxPlan
      .additionalTaxes .additionalTaxes additionalTaxes_every_paragraph (.shortAccumulation true)
  | .needs537 => interpretationOf library additionalTaxesCode surtaxPlan
      .additionalTaxes .additionalTaxes additionalTaxes_every_paragraph (.needs537 businessReserves)
  | .holdingCharge => interpretationOf library additionalTaxesCode surtaxPlan
      .additionalTaxes .additionalTaxes additionalTaxes_every_paragraph (.holdingCharge true 89170)
  | .shortHolding => interpretationOf library additionalTaxesCode surtaxPlan
      .additionalTaxes .additionalTaxes additionalTaxes_every_paragraph (.shortHolding true)
  | .total561 => interpretationOf library paidDividendsCode dividendsPlan
      .paidDividends .paidDividends paidDividends_every_paragraph (.total561 true (electedAfterClose 15) 80000)
  | .permitted562 => interpretationOf library paidDividendsCode dividendsPlan
      .paidDividends .paidDividends paidDividends_every_paragraph (.permitted562 liquidatedCompany)
  | .following563 => interpretationOf library paidDividendsCode dividendsPlan
      .paidDividends .paidDividends paidDividends_every_paragraph (.following563 true (electedAfterClose 15) 80000)
  | .carry564 => interpretationOf library paidDividendsCode dividendsPlan
      .paidDividends .paidDividends paidDividends_every_paragraph (.carry564 true ⟨19000,17000⟩ ⟨27000,32000⟩)
  | .consent565 => interpretationOf library paidDividendsCode dividendsPlan
      .paidDividends .paidDividends paidDividends_every_paragraph (.consent565 (regularConsent 6000))
  | .relief547 => interpretationOf library deficiencyDividendsCode claimPlan
      .deficiencyDividends .deficiencyDividends deficiencyDividends_every_paragraph (.relief547 (paymentAndClaim 1 1))
  | .taxable535 => interpretationOf library companyBasesCode companyBasesPlan
      .companyBases .companyBases companyBases_every_paragraph (.taxable535 adjustedReturn accumulation 31000)
  | .taxable545 => interpretationOf library companyBasesCode companyBasesPlan
      .companyBases .companyBases companyBases_every_paragraph (.taxable545 adjustedReturn ordinaryItems (electedAfterClose 15) none)
  | .character543 => interpretationOf library holdingCharacterCode incomeCharacterPlan
      .holdingCharacter .holdingCharacter holdingCharacter_every_paragraph (.character543 (characterExample 15))
  | .source245 => interpretationOf library corporateDRDCode receivedPlan
      .corporateDRD .corporateDRD corporateDRD_every_paragraph (.source245 internationalCompany)
  | .abroad245a => interpretationOf library corporateDRDCode receivedPlan
      .corporateDRD .corporateDRD corporateDRD_every_paragraph (.abroad245a internationalCompany)
  | .allowed246 => interpretationOf library corporateDRDCode receivedPlan
      .corporateDRD .corporateDRD corporateDRD_every_paragraph (.allowed246 bankDividend)
  | .funded246a => interpretationOf library corporateDRDCode receivedPlan
      .corporateDRD .corporateDRD corporateDRD_every_paragraph (.funded246a financedExample)
  | .trust247 => interpretationOf library companyAllowancesCode specialAllowancePlan
      .companyAllowances .companyAllowances companyAllowances_every_paragraph (.trust247 contributedProperty)
  | .export250 => interpretationOf library companyAllowancesCode specialAllowancePlan
      .companyAllowances .companyAllowances companyAllowances_every_paragraph (.export250 (sampleExport 17))
  | .offsets24344 => interpretationOf library waterInvestmentCode waterPlan
      .waterInvestment .waterInvestment waterInvestment_every_paragraph (.offsets24344 edgeInvestment)
  | .receipts24411 => interpretationOf library waterInvestmentCode waterPlan
      .waterInvestment .waterInvestment waterInvestment_every_paragraph (.receipts24411 edgeInvestment)
  | .stock305 => interpretationOf library stockEntitlementsCode stockPayoutPlan
      .stockEntitlements .stockEntitlements stockEntitlements_every_paragraph (.stock305 simpleShare)
  | .preferred306 => interpretationOf library stockEntitlementsCode stockPayoutPlan
      .stockEntitlements .stockEntitlements stockEntitlements_every_paragraph (.preferred306 saleOfPreferred)
  | .rights307 => interpretationOf library stockEntitlementsCode stockPayoutPlan
      .stockEntitlements .stockEntitlements stockEntitlements_every_paragraph (.rights307 (rightsSample 1500))
  | .source24456 => interpretationOf library stockEntitlementsCode stockPayoutPlan
      .stockEntitlements .stockEntitlements stockEntitlements_every_paragraph (.source24456 preferredHere)
  | .asset311 => interpretationOf library profitsAndPayoutCode companyProfitPlan
      .profitsAndPayout .profitsAndPayout profitsAndPayout_every_paragraph (.asset311 encumberedPayout)
  | .profits312 => interpretationOf library profitsAndPayoutCode companyProfitPlan
      .profitsAndPayout .profitsAndPayout profitsAndPayout_every_paragraph (.profits312 singlePayout)
  | .character316 => interpretationOf library profitsAndPayoutCode companyProfitPlan
      .profitsAndPayout .profitsAndPayout profitsAndPayout_every_paragraph (.character316 fiscalFund)
  | .green24457 => interpretationOf library profitsAndPayoutCode companyProfitPlan
      .profitsAndPayout .profitsAndPayout profitsAndPayout_every_paragraph (.green24457 greenBuilding)
  | .individual17321 => interpretationOf library payoutAdoptionCode payoutConformityPlan
      .payoutAdoption .payoutAdoption payoutAdoption_every_paragraph (.individual17321 (ordinaryAdoption false))
  | .company24451 => interpretationOf library payoutAdoptionCode payoutConformityPlan
      .payoutAdoption .payoutAdoption payoutAdoption_every_paragraph (.company24451 (ordinaryAdoption true))
  | .debt385 => interpretationOf library debtCharacterCode issueCharacterPlan
      .debtCharacter .debtCharacter debtCharacter_every_paragraph (.debt385 hybridDebt)
  | .foreign367 => interpretationOf library overseasContributionsCode foreignTransferPlan
      .overseasContributions .overseasContributions overseasContributions_every_paragraph (.foreign367 patentAbroad)
  | .individual173211 => interpretationOf library overseasContributionsCode foreignTransferPlan
      .overseasContributions .overseasContributions overseasContributions_every_paragraph (.individual173211 factoryAbroad)
  | .corporation244541 => interpretationOf library overseasContributionsCode foreignTransferPlan
      .overseasContributions .overseasContributions overseasContributions_every_paragraph (.corporation244541 factoryAbroad)
  | .issue351 => interpretationOf library foundersExchangeCode controlledIssuePlan
      .foundersExchange .foundersExchange foundersExchange_every_paragraph (.issue351 newShares)
  | .owner358 => interpretationOf library exchangedBasisCode exchangedBasisPlan
      .exchangedBasis .exchangedBasis exchangedBasis_every_paragraph (.owner358 retainedAndNew)
  | .issuer362 => interpretationOf library exchangedBasisCode exchangedBasisPlan
      .exchangedBasis .exchangedBasis exchangedBasis_every_paragraph (.issuer362 (.property mixedBases))
  | .shareholder354 => interpretationOf library reorganizationReceiptsCode mixedReceiptPlan
      .reorganizationReceipts .reorganizationReceipts reorganizationReceipts_every_paragraph (.shareholder354 excessDebenture)
  | .extra356 => interpretationOf library reorganizationReceiptsCode mixedReceiptPlan
      .reorganizationReceipts .reorganizationReceipts reorganizationReceipts_every_paragraph (.extra356 excessDebenture)
  | .corporation361 => interpretationOf library reorganizationReceiptsCode mixedReceiptPlan
      .reorganizationReceipts .reorganizationReceipts reorganizationReceipts_every_paragraph (.corporation361 planCreditors)
  | .divide355 => interpretationOf library divisionAndAcquisitionCode controlledDistribution
      .divisionAndAcquisition .divisionAndAcquisition divisionAndAcquisition_every_paragraph (.divide355 (operatingDivision 5000))
  | .deemed24455 => interpretationOf library stateInsurerCode insurerPlan
      .stateInsurer .stateInsurer stateInsurer_every_paragraph (.deemed24455 (premiumGroup 50001))
  | .transfer24465 => interpretationOf library stateInsurerCode insurerPlan
      .stateInsurer .stateInsurer stateInsurer_every_paragraph (.transfer24465 insurerSale)
  | .grouped542 => interpretationOf library holdingsAndGroupCode closeCompanyPlan
      .holdingsAndGroup .holdingsAndGroup holdingsAndGroup_every_paragraph (.grouped542 (parentDividendCase 5000))
  | .traced544 => interpretationOf library holdingsAndGroupCode closeCompanyPlan
      .holdingsAndGroup .holdingsAndGroup holdingsAndGroup_every_paragraph (.traced544 (registerExample false))
  | .nexus23101 => interpretationOf library companyBusinessTestsCode businessPresencePlan
      .companyBusinessTests .companyBusinessTests companyBusinessTests_every_paragraph (.nexus23101 (TaxLaw.EnterpriseLaw.factsOf (TaxLaw.EnterpriseLaw.outsider 1)))
  | .purchasing231015 => interpretationOf library companyBusinessTestsCode businessPresencePlan
      .companyBusinessTests .companyBusinessTests companyBusinessTests_every_paragraph (.purchasing231015 (TaxLaw.EnterpriseLaw.candidate 0 true))
  | .shares23102 => interpretationOf library companyBusinessTestsCode businessPresencePlan
      .companyBusinessTests .companyBusinessTests companyBusinessTests_every_paragraph (.shares23102 ⟨true,false,true⟩)
  | .convention23104 => interpretationOf library companyBusinessTestsCode businessPresencePlan
      .companyBusinessTests .companyBusinessTests companyBusinessTests_every_paragraph (.convention23104 (TaxLaw.EnterpriseLaw.conventionGroup 0))
  | .duration23113 => interpretationOf library companyBusinessTestsCode businessPresencePlan
      .companyBusinessTests .companyBusinessTests companyBusinessTests_every_paragraph (.duration23113 (TaxLaw.EnterpriseLaw.december 16))
  | .dormant23114 => interpretationOf library companyBusinessTestsCode businessPresencePlan
      .companyBusinessTests .companyBusinessTests companyBusinessTests_every_paragraph (.dormant23114 (TaxLaw.EnterpriseLaw.december 17))
  | .minimum23153 => interpretationOf library companyAnnualFloorCode minimumForCompanyPlan
      .companyAnnualFloor .companyAnnualFloor companyAnnualFloor_every_paragraph (.minimum23153 (militaryCase 250000 (-1)))
  | .relief23156 => interpretationOf library companyAnnualFloorCode minimumForCompanyPlan
      .companyAnnualFloor .companyAnnualFloor companyAnnualFloor_every_paragraph (.relief23156 (TaxLaw.EnterpriseLaw.remission false))
  | .rate11 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.rate11 (.domestic .ordinary 91160))
  | .company23151 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.company23151 (TaxLaw.EnterpriseLaw.measureAt .operating 2025 false))
  | .start231511 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.start231511 (TaxLaw.EnterpriseLaw.measureAt .operating 2025 false))
  | .leave231512 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.leave231512 (TaxLaw.EnterpriseLaw.closed .operating true))
  | .bank23181 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.bank23181 (TaxLaw.EnterpriseLaw.measureAt .bank 2025 false) none)
  | .financing23183 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.financing23183 (TaxLaw.EnterpriseLaw.measureAt .financing 2025 false))
  | .start231831 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.start231831 (TaxLaw.EnterpriseLaw.measureAt .financing 2025 false))
  | .leave231832 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.leave231832 (TaxLaw.EnterpriseLaw.closed .financing true))
  | .rate23186 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.rate23186 (TaxLaw.EnterpriseLaw.measureAt .financing 2025 false))
  | .source23501 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.source23501 sourceSmall)
  | .move23504 => interpretationOf library annualIssuerRatesCode issuerPeriodPlan
      .annualIssuerRates .annualIssuerRates annualIssuerRates_every_paragraph (.move23504 ⟨2024,2025⟩)
  | .levy23154 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.levy23154 ⟨true,.specialFranchiseRealty,true,false,20000,5000⟩)
  | .posting23155 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.posting23155 misplacedOrdinary)
  | .retained23182 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.retained23182 ⟨⟨.bank,false⟩,2025,true,.salesOrUse⟩)
  | .receipt23187 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.receipt23187 ⟨true,true,TaxLaw.EnterpriseLaw.receiptExample⟩)
  | .posting23188 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.posting23188 misplacedFinance)
  | .offset23503 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.offset23503 ⟨1768,800,true⟩ (some misplacedChapter))
  | .filed23331 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.filed23331 TaxLaw.EnterpriseLaw.departed)
  | .final23332 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.final23332 (TaxLaw.EnterpriseLaw.reliefAt 10) none)
  | .finance233325 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.finance233325 ⟨⟨.financing,false⟩,true,false⟩)
  | .pending23333 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.pending23333 determinedFinancialRate)
  | .help23335 => interpretationOf library issuerClosingCreditsCode closeAndCreditsPlan
      .issuerClosingCredits .issuerClosingCredits issuerClosingCredits_every_paragraph (.help23335 ⟨true,true,true⟩)
  | .early6425 => interpretationOf library companyEstimateRefundCode adjustmentDayPlan
      .companyEstimateRefund .companyEstimateRefund companyEstimateRefund_every_paragraph (.early6425 (release4466 false))
  | .bank19021 => interpretationOf library stateCompanyEstimatesCode stateEstimatePlan
      .stateCompanyEstimates .stateCompanyEstimates stateCompanyEstimates_every_paragraph (.bank19021 ⟨true,100000,800⟩)
  | .amount19023 => interpretationOf library stateCompanyEstimatesCode stateEstimatePlan
      .stateCompanyEstimates .stateCompanyEstimates stateCompanyEstimates_every_paragraph (.amount19023 (newlyOwned 6))
  | .dates19025 => interpretationOf library stateCompanyEstimatesCode stateEstimatePlan
      .stateCompanyEstimates .stateCompanyEstimates stateCompanyEstimates_every_paragraph (.dates19025 (newlyOwned 6))
  | .revise19026 => interpretationOf library stateCompanyEstimatesCode stateEstimatePlan
      .stateCompanyEstimates .stateCompanyEstimates stateCompanyEstimates_every_paragraph (.revise19026 increasedAnnual)
  | .initial19027 => interpretationOf library stateCompanyEstimatesCode stateEstimatePlan
      .stateCompanyEstimates .stateCompanyEstimates stateCompanyEstimates_every_paragraph (.initial19027 (septemberStart 15))
  | .penalty19150 => interpretationOf library stateCompanyEstimatesCode stateEstimatePlan
      .stateCompanyEstimates .stateCompanyEstimates stateCompanyEstimates_every_paragraph (.penalty19150 (septemberStart 16))
  | .underpaid6655 => interpretationOf library corporateFederalRiskCode federalEstimateRiskPlan
      .corporateFederalRisk .corporateFederalRisk corporateFederalRisk_every_paragraph (.underpaid6655 (federalSecond true))
  | .addition19142 => interpretationOf library companyEstimateRiskCode stateRiskPlan
      .companyEstimateRisk .companyEstimateRisk companyEstimateRisk_every_paragraph (.addition19142 (stateFirst (twoStatePayments false 119999 0)))
  | .measured19144 => interpretationOf library companyEstimateRiskCode stateRiskPlan
      .companyEstimateRisk .companyEstimateRisk companyEstimateRisk_every_paragraph (.measured19144 (stateFirst (twoStatePayments false 119999 0)))
  | .cutoff19145 => interpretationOf library companyEstimateRiskCode stateRiskPlan
      .companyEstimateRisk .companyEstimateRisk companyEstimateRisk_every_paragraph (.cutoff19145 (stateFirst (twoStatePayments true 120000 300000)))
  | .safe19147 => interpretationOf library companyEstimateRiskCode stateRiskPlan
      .companyEstimateRisk .companyEstimateRisk companyEstimateRisk_every_paragraph (.safe19147 (stateFirst (twoStatePayments true 120000 580000)))
  | .seasonal19148 => interpretationOf library companyEstimateRiskCode stateRiskPlan
      .companyEstimateRisk .companyEstimateRisk companyEstimateRisk_every_paragraph (.seasonal19148 (seasonalCAQuarter 0))
  | .limited19149 => interpretationOf library companyEstimateRiskCode stateRiskPlan
      .companyEstimateRisk .companyEstimateRisk companyEstimateRisk_every_paragraph (.limited19149 (stateFirst (minimumDueOnly false)))
  | .revoked19151 => interpretationOf library companyEstimateRiskCode stateRiskPlan
      .companyEstimateRisk .companyEstimateRisk companyEstimateRisk_every_paragraph (.revoked19151 (exemptAfterNotice false))
  | .liens357 => interpretationOf library mergerDefinitionsCode mergerDefinitionPlan
      .mergerDefinitions .mergerDefinitions mergerDefinitions_every_paragraph (.liens357 (lienTransfer .business))
  | .forms368 => interpretationOf library mergerDefinitionsCode mergerDefinitionPlan
      .mergerDefinitions .mergerDefinitions mergerDefinitions_every_paragraph (.forms368 (cashC 1 200000) .assetsC)
  | .borrowed23251 => interpretationOf library mergerDefinitionsCode mergerDefinitionPlan
      .mergerDefinitions .mergerDefinitions mergerDefinitions_every_paragraph (.borrowed23251 (cashC 1 199999) .assetsC)
  | .predecessor381 => interpretationOf library predecessorItemsCode predecessorPlan
      .predecessorItems .predecessorItems predecessorItems_every_paragraph (.predecessor381 businessTransferred)
  | .transferYear23253 => interpretationOf library predecessorItemsCode predecessorPlan
      .predecessorItems .predecessorItems predecessorItems_every_paragraph (.transferYear23253 (closingC 0) closingCharge)
  | .substituted24471 => interpretationOf library predecessorItemsCode predecessorPlan
      .predecessorItems .predecessorItems predecessorItems_every_paragraph (.substituted24471 (closingC 0))
  | .blocked244715 => interpretationOf library predecessorItemsCode predecessorPlan
      .predecessorItems .predecessorItems predecessorItems_every_paragraph (.blocked244715 businessTransferred)
  | .blocked173225 => interpretationOf library predecessorItemsCode predecessorPlan
      .predecessorItems .predecessorItems predecessorItems_every_paragraph (.blocked173225 businessTransferred)
  | .limited382 => interpretationOf library changesAndLossesCode annualChangePlan
      .changesAndLosses .changesAndLosses changesAndLosses_every_paragraph (.limited382 (restrictedVintage 500001))
  | .california24459 => interpretationOf library changesAndLossesCode annualChangePlan
      .changesAndLosses .changesAndLosses changesAndLosses_every_paragraph (.california24459 {restrictedVintage 500001 with company := treasuryReorganization})
  | .california17323 => interpretationOf library changesAndLossesCode annualChangePlan
      .changesAndLosses .changesAndLosses changesAndLosses_every_paragraph (.california17323 {restrictedVintage 500001 with priorOperatingLoss := 0,disallowedInterest := 50000})
  | .bank24458 => interpretationOf library changesAndLossesCode annualChangePlan
      .changesAndLosses .changesAndLosses changesAndLosses_every_paragraph (.bank24458 ⟨true,some ⟨2008,12,15⟩⟩)
  | .discharge24472 => interpretationOf library changesAndLossesCode annualChangePlan
      .changesAndLosses .changesAndLosses changesAndLosses_every_paragraph (.discharge24472 TaxLaw.EnterpriseLaw.calendar25 ⟨2025,6,30⟩)
  | .excess383 => interpretationOf library limitedCreditsAndGainsCode restrictedAttributesPlan
      .limitedCreditsAndGains .limitedCreditsAndGains limitedCreditsAndGains_every_paragraph (.excess383 carryExample383)
  | .crossed384 => interpretationOf library limitedCreditsAndGainsCode restrictedAttributesPlan
      .limitedCreditsAndGains .limitedCreditsAndGains limitedCreditsAndGains_every_paragraph (.crossed384 (boughtCompany 50))
  | .local24481 => interpretationOf library limitedCreditsAndGainsCode restrictedAttributesPlan
      .limitedCreditsAndGains .limitedCreditsAndGains limitedCreditsAndGains_every_paragraph (.local24481 carryExample383 .chapter3_5)
  | .organizationUS => interpretationOf library companyChargesCode chargesPlan
      .companyCharges .companyCharges companyCharges_every_paragraph (.organizationUS (incorporationBills 4500))
  | .conversionUS => interpretationOf library companyChargesCode chargesPlan
      .companyCharges .companyCharges companyCharges_every_paragraph (.conversionUS TaxLaw.CompanyGroupLaw.partialBorrowingCost)
  | .organizationCA => interpretationOf library companyChargesCode chargesPlan
      .companyCharges .companyCharges companyCharges_every_paragraph (.organizationCA (incorporationBills 4500))
  | .definitionCA => interpretationOf library companyChargesCode chargesPlan
      .companyCharges .companyCharges companyCharges_every_paragraph (.definitionCA (incorporationBills 4500).bills)
  | .electionCA => interpretationOf library companyChargesCode chargesPlan
      .companyCharges .companyCharges companyCharges_every_paragraph (.electionCA (incorporationBills 4500))
  | .conversionCA => interpretationOf library companyChargesCode chargesPlan
      .companyCharges .companyCharges companyCharges_every_paragraph (.conversionCA TaxLaw.CompanyGroupLaw.partialBorrowingCost)
  | .constructive => interpretationOf library shareholderAttributionCode attributionPlan
      .shareholderAttribution .shareholderAttribution shareholderAttribution_every_paragraph (.constructive optionPaths)

def catalog : List Code := [
  .accumulatedCharge, .within532, .purposeEvidence, .burden534, .shortAccumulation,
  .needs537, .holdingCharge, .shortHolding, .total561, .permitted562,
  .following563, .carry564, .consent565, .relief547, .taxable535,
  .taxable545, .character543, .source245, .abroad245a, .allowed246,
  .funded246a, .trust247, .export250, .offsets24344, .receipts24411,
  .stock305, .preferred306, .rights307, .source24456, .asset311,
  .profits312, .character316, .green24457, .individual17321, .company24451,
  .debt385, .foreign367, .individual173211, .corporation244541, .issue351,
  .owner358, .issuer362, .shareholder354, .extra356, .corporation361,
  .divide355, .deemed24455, .transfer24465, .grouped542, .traced544,
  .nexus23101, .purchasing231015, .shares23102, .convention23104, .duration23113,
  .dormant23114, .minimum23153, .relief23156, .rate11, .company23151,
  .start231511, .leave231512, .bank23181, .financing23183, .start231831,
  .leave231832, .rate23186, .source23501, .move23504, .levy23154,
  .posting23155, .retained23182, .receipt23187, .posting23188, .offset23503,
  .filed23331, .final23332, .finance233325, .pending23333, .help23335,
  .early6425, .bank19021, .amount19023, .dates19025, .revise19026,
  .initial19027, .penalty19150, .underpaid6655, .addition19142, .measured19144,
  .cutoff19145, .safe19147, .seasonal19148, .limited19149, .revoked19151,
  .liens357, .forms368, .borrowed23251, .predecessor381, .transferYear23253,
  .substituted24471, .blocked244715, .blocked173225, .limited382, .california24459,
  .california17323, .bank24458, .discharge24472, .excess383, .crossed384,
  .local24481, .organizationUS, .conversionUS, .organizationCA, .definitionCA,
  .electionCA, .conversionCA, .constructive]
end TaxLaw.CorporateEarningsLaw

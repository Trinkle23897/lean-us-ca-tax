import TaxLaw.BusinessCreditsElectingSRules
namespace TaxLaw.BusinessCreditsElectingSLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def electingSCode : ElectingSQuestion → Code
  | .qualifyElection .. => .qualifyElection
  | .selectElection .. => .selectElection
  | .effectElection .. => .effectElection
  | .chosenSYear .. => .chosenSYear
  | .preEnactmentChoice .. => .preEnactmentChoice

theorem electingS_every_paragraph (x : ElectingSQuestion) :
    coveredRows (electingSPlan x) (electingSCode x).words ∧
    consequence ⟨electingSCode x,some true,.electingS x⟩ = .effect (.electingS (decidePlan (electingSPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def sOwnersTaxCode : SOwnersTaxQuestion → Code
  | .memberItems .. => .memberItems
  | .memberBasis .. => .memberBasis
  | .memberDraws .. => .memberDraws
  | .sCorporateInteraction .. => .sCorporateInteraction
  | .sBenefitOwnership .. => .sBenefitOwnership
  | .sCrossBorder .. => .sCrossBorder
  | .sEntryGain .. => .sEntryGain
  | .sPassiveIncome .. => .sPassiveIncome
  | .sProRataAndWindow .. => .sProRataAndWindow

theorem sOwnersTax_every_paragraph (x : SOwnersTaxQuestion) :
    coveredRows (sOwnersTaxPlan x) (sOwnersTaxCode x).words ∧
    consequence ⟨sOwnersTaxCode x,some true,.sOwnersTax x⟩ = .effect (.sOwnersTax (decidePlan (sOwnersTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def perUnitRetainsCode : PerUnitRetainsQuestion → Code
  | .farmerQualification .. => .farmerQualification
  | .scopeOfIssuer .. => .scopeOfIssuer
  | .paidDuringWindow .. => .paidDuringWindow
  | .redeemedCertificates .. => .redeemedCertificates
  | .taxableToMember .. => .taxableToMember
  | .cooperativeAgreements .. => .cooperativeAgreements

theorem perUnitRetains_every_paragraph (x : PerUnitRetainsQuestion) :
    coveredRows (perUnitRetainsPlan x) (perUnitRetainsCode x).words ∧
    consequence ⟨perUnitRetainsCode x,some true,.perUnitRetains x⟩ = .effect (.perUnitRetains (decidePlan (perUnitRetainsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def zoneMeasuresCode : ZoneMeasuresQuestion → Code
  | .designateRegion .. => .designateRegion
  | .eligibleCensus .. => .eligibleCensus
  | .regionOfficials .. => .regionOfficials
  | .regionalIssue .. => .regionalIssue
  | .regionalExpense .. => .regionalExpense
  | .regionalReplacement .. => .regionalReplacement
  | .regionalOperator .. => .regionalOperator
  | .regionalProperty .. => .regionalProperty
  | .regionalGuidance .. => .regionalGuidance

theorem zoneMeasures_every_paragraph (x : ZoneMeasuresQuestion) :
    coveredRows (zoneMeasuresPlan x) (zoneMeasuresCode x).words ∧
    consequence ⟨zoneMeasuresCode x,some true,.zoneMeasures x⟩ = .effect (.zoneMeasures (decidePlan (zoneMeasuresPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def groupTaxLinksCode : GroupTaxLinksQuestion → Code
  | .groupMeasures .. => .groupMeasures
  | .groupChains .. => .groupChains
  | .groupCross .. => .groupCross
  | .groupApportion .. => .groupApportion
  | .groupEarningsCap .. => .groupEarningsCap
  | .controlByStock .. => .controlByStock

theorem groupTaxLinks_every_paragraph (x : GroupTaxLinksQuestion) :
    coveredRows (groupTaxLinksPlan x) (groupTaxLinksCode x).words ∧
    consequence ⟨groupTaxLinksCode x,some true,.groupTaxLinks x⟩ = .effect (.groupTaxLinks (decidePlan (groupTaxLinksPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def regulatedBanksCode : RegulatedBanksQuestion → Code
  | .financialAssets .. => .financialAssets
  | .fundParticipant .. => .fundParticipant
  | .institutionReserves .. => .institutionReserves
  | .accountsWithdrawable .. => .accountsWithdrawable
  | .savingsSeparateLife .. => .savingsSeparateLife

theorem regulatedBanks_every_paragraph (x : RegulatedBanksQuestion) :
    coveredRows (regulatedBanksPlan x) (regulatedBanksCode x).words ∧
    consequence ⟨regulatedBanksCode x,some true,.regulatedBanks x⟩ = .effect (.regulatedBanks (decidePlan (regulatedBanksPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def territoryIncomeCode : TerritoryIncomeQuestion → Code
  | .alienGrossBeforeTreaties .. => .alienGrossBeforeTreaties
  | .alienCostRecovery .. => .alienCostRecovery
  | .alienQualifyingReturn .. => .alienQualifyingReturn
  | .businessThroughEntity .. => .businessThroughEntity
  | .alienOnIsland .. => .alienOnIsland
  | .communityNonresident .. => .communityNonresident
  | .internationalPublicService .. => .internationalPublicService
  | .alienCreditBasket .. => .alienCreditBasket
  | .pacificIncome .. => .pacificIncome
  | .islandSplit .. => .islandSplit
  | .puertoRicoExclusion .. => .puertoRicoExclusion
  | .territoryLocalRelief .. => .territoryLocalRelief
  | .residencyOfIslands .. => .residencyOfIslands

theorem territoryIncome_every_paragraph (x : TerritoryIncomeQuestion) :
    coveredRows (territoryIncomePlan x) (territoryIncomeCode x).words ∧
    consequence ⟨territoryIncomeCode x,some true,.territoryIncome x⟩ = .effect (.territoryIncome (decidePlan (territoryIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def extractionByOwnerCode : ExtractionByOwnerQuestion → Code
  | .ownResources .. => .ownResources
  | .mineralRate .. => .mineralRate
  | .mineDevelopment .. => .mineDevelopment
  | .priorExploration .. => .priorExploration
  | .wellLimit .. => .wellLimit

theorem extractionByOwner_every_paragraph (x : ExtractionByOwnerQuestion) :
    coveredRows (extractionByOwnerPlan x) (extractionByOwnerCode x).words ∧
    consequence ⟨extractionByOwnerCode x,some true,.extractionByOwner x⟩ = .effect (.extractionByOwner (decidePlan (extractionByOwnerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignIncomeAgentCode : ForeignIncomeAgentQuestion → Code
  | .foreignIndividualCharge .. => .foreignIndividualCharge
  | .foreignEntityCharge .. => .foreignEntityCharge
  | .connectedEntityCharge .. => .connectedEntityCharge
  | .nonresidentCarrier .. => .nonresidentCarrier
  | .foreignIncomeCross .. => .foreignIncomeCross
  | .transportCents .. => .transportCents
  | .sourceCollection .. => .sourceCollection
  | .corporateCollection .. => .corporateCollection
  | .organizationalCollection .. => .organizationalCollection
  | .oneTaxCollection .. => .oneTaxCollection

theorem foreignIncomeAgent_every_paragraph (x : ForeignIncomeAgentQuestion) :
    coveredRows (foreignIncomeAgentPlan x) (foreignIncomeAgentCode x).words ∧
    consequence ⟨foreignIncomeAgentCode x,some true,.foreignIncomeAgent x⟩ = .effect (.foreignIncomeAgent (decidePlan (foreignIncomeAgentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignRealtyCode : ForeignRealtyQuestion → Code
  | .assetFIRPTA .. => .assetFIRPTA
  | .priceFIRPTA .. => .priceFIRPTA
  | .pricePartnershipAgent .. => .pricePartnershipAgent

theorem foreignRealty_every_paragraph (x : ForeignRealtyQuestion) :
    coveredRows (foreignRealtyPlan x) (foreignRealtyCode x).words ∧
    consequence ⟨foreignRealtyCode x,some true,.foreignRealty x⟩ = .effect (.foreignRealty (decidePlan (foreignRealtyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exchangeInstrumentCode : ExchangeInstrumentQuestion → Code
  | .fxAsset .. => .fxAsset

theorem exchangeInstrument_every_paragraph (x : ExchangeInstrumentQuestion) :
    coveredRows (exchangeInstrumentPlan x) (exchangeInstrumentCode x).words ∧
    consequence ⟨exchangeInstrumentCode x,some true,.exchangeInstrument x⟩ = .effect (.exchangeInstrument (decidePlan (exchangeInstrumentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exemptStatusCode : ExemptStatusQuestion → Code
  | .operatingProfits .. => .operatingProfits
  | .lostCharity .. => .lostCharity
  | .welfarePlan .. => .welfarePlan
  | .socialApplication .. => .socialApplication
  | .foundationTermination .. => .foundationTermination
  | .charitableInstrument .. => .charitableInstrument
  | .publicCharity .. => .publicCharity

theorem exemptStatus_every_paragraph (x : ExemptStatusQuestion) :
    coveredRows (exemptStatusPlan x) (exemptStatusCode x).words ∧
    consequence ⟨exemptStatusCode x,some true,.exemptStatus x⟩ = .effect (.exemptStatus (decidePlan (exemptStatusPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def body501Code : Body501Question → Code
  | .exemptionAnalysis .. => .exemptionAnalysis

theorem body501_every_paragraph (x : Body501Question) :
    coveredRows (body501Plan x) (body501Code x).words ∧
    consequence ⟨body501Code x,some true,.body501 x⟩ = .effect (.body501 (decidePlan (body501Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def specialCommunityIncomeCode : SpecialCommunityIncomeQuestion → Code
  | .campaignIncome .. => .campaignIncome
  | .associationTax .. => .associationTax

theorem specialCommunityIncome_every_paragraph (x : SpecialCommunityIncomeQuestion) :
    coveredRows (specialCommunityIncomePlan x) (specialCommunityIncomeCode x).words ∧
    consequence ⟨specialCommunityIncomeCode x,some true,.specialCommunityIncome x⟩ = .effect (.specialCommunityIncome (decidePlan (specialCommunityIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exemptUBITCode : ExemptUBITQuestion → Code
  | .incomeTrade .. => .incomeTrade
  | .activityTrade .. => .activityTrade
  | .financeTrade .. => .financeTrade

theorem exemptUBIT_every_paragraph (x : ExemptUBITQuestion) :
    coveredRows (exemptUBITPlan x) (exemptUBITCode x).words ∧
    consequence ⟨exemptUBITCode x,some true,.exemptUBIT x⟩ = .effect (.exemptUBIT (decidePlan (exemptUBITPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exemptIssuesCode : ExemptIssuesQuestion → Code
  | .privateIssue .. => .privateIssue
  | .purposeFacility .. => .purposeFacility

theorem exemptIssues_every_paragraph (x : ExemptIssuesQuestion) :
    coveredRows (exemptIssuesPlan x) (exemptIssuesCode x).words ∧
    consequence ⟨exemptIssuesCode x,some true,.exemptIssues x⟩ = .effect (.exemptIssues (decidePlan (exemptIssuesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mortgageRevenueCode : MortgageRevenueQuestion → Code
  | .financeHome .. => .financeHome

theorem mortgageRevenue_every_paragraph (x : MortgageRevenueQuestion) :
    coveredRows (mortgageRevenuePlan x) (mortgageRevenueCode x).words ∧
    consequence ⟨mortgageRevenueCode x,some true,.mortgageRevenue x⟩ = .effect (.mortgageRevenue (decidePlan (mortgageRevenuePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def municipalCreditsCode : MunicipalCreditsQuestion → Code
  | .smallProjects .. => .smallProjects
  | .charityBorrowing .. => .charityBorrowing

theorem municipalCredits_every_paragraph (x : MunicipalCreditsQuestion) :
    coveredRows (municipalCreditsPlan x) (municipalCreditsCode x).words ∧
    consequence ⟨municipalCreditsCode x,some true,.municipalCredits x⟩ = .effect (.municipalCredits (decidePlan (municipalCreditsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def capAndApprovalCode : CapAndApprovalQuestion → Code
  | .volumeLimits .. => .volumeLimits
  | .issueConditions .. => .issueConditions

theorem capAndApproval_every_paragraph (x : CapAndApprovalQuestion) :
    coveredRows (capAndApprovalPlan x) (capAndApprovalCode x).words ∧
    consequence ⟨capAndApprovalCode x,some true,.capAndApproval x⟩ = .effect (.capAndApproval (decidePlan (capAndApprovalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def arbitrageReviewCode : ArbitrageReviewQuestion → Code
  | .arbitragePayments .. => .arbitragePayments

theorem arbitrageReview_every_paragraph (x : ArbitrageReviewQuestion) :
    coveredRows (arbitrageReviewPlan x) (arbitrageReviewCode x).words ∧
    consequence ⟨arbitrageReviewCode x,some true,.arbitrageReview x⟩ = .effect (.arbitrageReview (decidePlan (arbitrageReviewPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def municipalReportingCode : MunicipalReportingQuestion → Code
  | .requirements149 .. => .requirements149
  | .afterIssuance .. => .afterIssuance

theorem municipalReporting_every_paragraph (x : MunicipalReportingQuestion) :
    coveredRows (municipalReportingPlan x) (municipalReportingCode x).words ∧
    consequence ⟨municipalReportingCode x,some true,.municipalReporting x⟩ = .effect (.municipalReporting (decidePlan (municipalReportingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateMandateReviewCode : StateMandateReviewQuestion → Code
  | .healthPlan61000 .. => .healthPlan61000
  | .healthPlan61005 .. => .healthPlan61005
  | .healthPlan61010 .. => .healthPlan61010
  | .healthPlan61015 .. => .healthPlan61015
  | .healthPlan61020 .. => .healthPlan61020
  | .healthPlan61023 .. => .healthPlan61023
  | .healthPlan61025 .. => .healthPlan61025
  | .healthPlan61030 .. => .healthPlan61030
  | .healthPlan61045 .. => .healthPlan61045
  | .healthPlan61050 .. => .healthPlan61050

theorem stateMandateReview_every_paragraph (x : StateMandateReviewQuestion) :
    coveredRows (stateMandateReviewPlan x) (stateMandateReviewCode x).words ∧
    consequence ⟨stateMandateReviewCode x,some true,.stateMandateReview x⟩ = .effect (.stateMandateReview (decidePlan (stateMandateReviewPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def insurerAllowancesCode : InsurerAllowancesQuestion → Code
  | .housingInsurer12207 .. => .housingInsurer12207
  | .housingInsurer12206A .. => .housingInsurer12206A
  | .housingInsurer12206B .. => .housingInsurer12206B
  | .housingInsurer12206C .. => .housingInsurer12206C

theorem insurerAllowances_every_paragraph (x : InsurerAllowancesQuestion) :
    coveredRows (insurerAllowancesPlan x) (insurerAllowancesCode x).words ∧
    consequence ⟨insurerAllowancesCode x,some true,.insurerAllowances x⟩ = .effect (.insurerAllowances (decidePlan (insurerAllowancesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .qualifyElection => interpretationOf library electingSCode electingSPlan
      .electingS .electingS electingS_every_paragraph (.qualifyElection ordinaryElection)
  | .selectElection => interpretationOf library electingSCode electingSPlan
      .electingS .electingS electingS_every_paragraph (.selectElection ordinaryElection)
  | .effectElection => interpretationOf library electingSCode electingSPlan
      .electingS .electingS electingS_every_paragraph (.effectElection ordinaryElection)
  | .chosenSYear => interpretationOf library electingSCode electingSPlan
      .electingS .electingS electingS_every_paragraph (.chosenSYear ordinaryElection)
  | .preEnactmentChoice => interpretationOf library electingSCode electingSPlan
      .electingS .electingS electingS_every_paragraph (.preEnactmentChoice ordinaryElection)
  | .memberItems => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.memberItems sOwnerLedger)
  | .memberBasis => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.memberBasis sOwnerLedger)
  | .memberDraws => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.memberDraws sOwnerLedger)
  | .sCorporateInteraction => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.sCorporateInteraction sOwnerLedger)
  | .sBenefitOwnership => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.sBenefitOwnership sOwnerLedger)
  | .sCrossBorder => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.sCrossBorder sOwnerLedger)
  | .sEntryGain => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.sEntryGain sOwnerLedger)
  | .sPassiveIncome => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.sPassiveIncome sOwnerLedger)
  | .sProRataAndWindow => interpretationOf library sOwnersTaxCode sOwnersTaxPlan
      .sOwnersTax .sOwnersTax sOwnersTax_every_paragraph (.sProRataAndWindow sOwnerLedger)
  | .farmerQualification => interpretationOf library perUnitRetainsCode perUnitRetainsPlan
      .perUnitRetains .perUnitRetains perUnitRetains_every_paragraph (.farmerQualification (farmIssuer 2000))
  | .scopeOfIssuer => interpretationOf library perUnitRetainsCode perUnitRetainsPlan
      .perUnitRetains .perUnitRetains perUnitRetains_every_paragraph (.scopeOfIssuer (farmIssuer 2000))
  | .paidDuringWindow => interpretationOf library perUnitRetainsCode perUnitRetainsPlan
      .perUnitRetains .perUnitRetains perUnitRetains_every_paragraph (.paidDuringWindow (farmIssuer 2000))
  | .redeemedCertificates => interpretationOf library perUnitRetainsCode perUnitRetainsPlan
      .perUnitRetains .perUnitRetains perUnitRetains_every_paragraph (.redeemedCertificates redeemedIssuer)
  | .taxableToMember => interpretationOf library perUnitRetainsCode perUnitRetainsPlan
      .perUnitRetains .perUnitRetains perUnitRetains_every_paragraph (.taxableToMember (farmIssuer 2000))
  | .cooperativeAgreements => interpretationOf library perUnitRetainsCode perUnitRetainsPlan
      .perUnitRetains .perUnitRetains perUnitRetains_every_paragraph (.cooperativeAgreements (farmIssuer 2000))
  | .designateRegion => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.designateRegion zoneFinancing)
  | .eligibleCensus => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.eligibleCensus zoneFinancing)
  | .regionOfficials => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.regionOfficials zoneFinancing)
  | .regionalIssue => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.regionalIssue zoneFinancing)
  | .regionalExpense => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.regionalExpense zoneFinancing)
  | .regionalReplacement => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.regionalReplacement zoneFinancing)
  | .regionalOperator => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.regionalOperator zoneFinancing)
  | .regionalProperty => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.regionalProperty zoneFinancing)
  | .regionalGuidance => interpretationOf library zoneMeasuresCode zoneMeasuresPlan
      .zoneMeasures .zoneMeasures zoneMeasures_every_paragraph (.regionalGuidance zoneFinancing)
  | .groupMeasures => interpretationOf library groupTaxLinksCode groupTaxLinksPlan
      .groupTaxLinks .groupTaxLinks groupTaxLinks_every_paragraph (.groupMeasures ownerChains)
  | .groupChains => interpretationOf library groupTaxLinksCode groupTaxLinksPlan
      .groupTaxLinks .groupTaxLinks groupTaxLinks_every_paragraph (.groupChains ownerChains)
  | .groupCross => interpretationOf library groupTaxLinksCode groupTaxLinksPlan
      .groupTaxLinks .groupTaxLinks groupTaxLinks_every_paragraph (.groupCross ownerChains)
  | .groupApportion => interpretationOf library groupTaxLinksCode groupTaxLinksPlan
      .groupTaxLinks .groupTaxLinks groupTaxLinks_every_paragraph (.groupApportion ownerChains)
  | .groupEarningsCap => interpretationOf library groupTaxLinksCode groupTaxLinksPlan
      .groupTaxLinks .groupTaxLinks groupTaxLinks_every_paragraph (.groupEarningsCap ownerChains)
  | .controlByStock => interpretationOf library groupTaxLinksCode groupTaxLinksPlan
      .groupTaxLinks .groupTaxLinks groupTaxLinks_every_paragraph (.controlByStock ownerChains)
  | .financialAssets => interpretationOf library regulatedBanksCode regulatedBanksPlan
      .regulatedBanks .regulatedBanks regulatedBanks_every_paragraph (.financialAssets institutionBook)
  | .fundParticipant => interpretationOf library regulatedBanksCode regulatedBanksPlan
      .regulatedBanks .regulatedBanks regulatedBanks_every_paragraph (.fundParticipant institutionBook)
  | .institutionReserves => interpretationOf library regulatedBanksCode regulatedBanksPlan
      .regulatedBanks .regulatedBanks regulatedBanks_every_paragraph (.institutionReserves institutionBook)
  | .accountsWithdrawable => interpretationOf library regulatedBanksCode regulatedBanksPlan
      .regulatedBanks .regulatedBanks regulatedBanks_every_paragraph (.accountsWithdrawable institutionBook)
  | .savingsSeparateLife => interpretationOf library regulatedBanksCode regulatedBanksPlan
      .regulatedBanks .regulatedBanks regulatedBanks_every_paragraph (.savingsSeparateLife institutionBook)
  | .alienGrossBeforeTreaties => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.alienGrossBeforeTreaties allowedAlien)
  | .alienCostRecovery => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.alienCostRecovery allowedAlien)
  | .alienQualifyingReturn => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.alienQualifyingReturn allowedAlien)
  | .businessThroughEntity => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.businessThroughEntity allowedAlien)
  | .alienOnIsland => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.alienOnIsland (islandsAllowance .samoa))
  | .communityNonresident => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.communityNonresident allowedAlien)
  | .internationalPublicService => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.internationalPublicService allowedAlien)
  | .alienCreditBasket => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.alienCreditBasket allowedAlien)
  | .pacificIncome => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.pacificIncome (islandsAllowance .samoa))
  | .islandSplit => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.islandSplit wagesVirgin)
  | .puertoRicoExclusion => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.puertoRicoExclusion (islandsAllowance .puertoRico))
  | .territoryLocalRelief => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.territoryLocalRelief wagesVirgin)
  | .residencyOfIslands => interpretationOf library territoryIncomeCode territoryIncomePlan
      .territoryIncome .territoryIncome territoryIncome_every_paragraph (.residencyOfIslands (islandsAllowance .puertoRico))
  | .ownResources => interpretationOf library extractionByOwnerCode extractionByOwnerPlan
      .extractionByOwner .extractionByOwner extractionByOwner_every_paragraph (.ownResources mineOutlay)
  | .mineralRate => interpretationOf library extractionByOwnerCode extractionByOwnerPlan
      .extractionByOwner .extractionByOwner extractionByOwner_every_paragraph (.mineralRate mineOutlay)
  | .mineDevelopment => interpretationOf library extractionByOwnerCode extractionByOwnerPlan
      .extractionByOwner .extractionByOwner extractionByOwner_every_paragraph (.mineDevelopment mineOutlay)
  | .priorExploration => interpretationOf library extractionByOwnerCode extractionByOwnerPlan
      .extractionByOwner .extractionByOwner extractionByOwner_every_paragraph (.priorExploration mineOutlay)
  | .wellLimit => interpretationOf library extractionByOwnerCode extractionByOwnerPlan
      .extractionByOwner .extractionByOwner extractionByOwner_every_paragraph (.wellLimit ordinaryWell)
  | .foreignIndividualCharge => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.foreignIndividualCharge (debtOwnerCharge 1000 true))
  | .foreignEntityCharge => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.foreignEntityCharge foreignCompanyCharge)
  | .connectedEntityCharge => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.connectedEntityCharge foreignCompanyCharge)
  | .nonresidentCarrier => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.nonresidentCarrier foreignCompanyCharge)
  | .foreignIncomeCross => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.foreignIncomeCross foreignCompanyCharge)
  | .transportCents => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.transportCents foreignCompanyCharge)
  | .sourceCollection => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.sourceCollection (debtOwnerCharge 1000 true))
  | .corporateCollection => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.corporateCollection foreignCompanyCharge)
  | .organizationalCollection => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.organizationalCollection foundationCharge)
  | .oneTaxCollection => interpretationOf library foreignIncomeAgentCode foreignIncomeAgentPlan
      .foreignIncomeAgent .foreignIncomeAgent foreignIncomeAgent_every_paragraph (.oneTaxCollection satisfiedNRA)
  | .assetFIRPTA => interpretationOf library foreignRealtyCode foreignRealtyPlan
      .foreignRealty .foreignRealty foreignRealty_every_paragraph (.assetFIRPTA realtyExample)
  | .priceFIRPTA => interpretationOf library foreignRealtyCode foreignRealtyPlan
      .foreignRealty .foreignRealty foreignRealty_every_paragraph (.priceFIRPTA realtyExample)
  | .pricePartnershipAgent => interpretationOf library foreignRealtyCode foreignRealtyPlan
      .foreignRealty .foreignRealty foreignRealty_every_paragraph (.pricePartnershipAgent realtyExample)
  | .fxAsset => interpretationOf library exchangeInstrumentCode exchangeInstrumentPlan
      .exchangeInstrument .exchangeInstrument exchangeInstrument_every_paragraph (.fxAsset (currencyReceipt 20001))
  | .operatingProfits => interpretationOf library exemptStatusCode exemptStatusPlan
      .exemptStatus .exemptStatus exemptStatus_every_paragraph (.operatingProfits (exemptLedger 60 true))
  | .lostCharity => interpretationOf library exemptStatusCode exemptStatusPlan
      .exemptStatus .exemptStatus exemptStatus_every_paragraph (.lostCharity (exemptLedger 60 true))
  | .welfarePlan => interpretationOf library exemptStatusCode exemptStatusPlan
      .exemptStatus .exemptStatus exemptStatus_every_paragraph (.welfarePlan (exemptLedger 60 true))
  | .socialApplication => interpretationOf library exemptStatusCode exemptStatusPlan
      .exemptStatus .exemptStatus exemptStatus_every_paragraph (.socialApplication (exemptLedger 60 true))
  | .foundationTermination => interpretationOf library exemptStatusCode exemptStatusPlan
      .exemptStatus .exemptStatus exemptStatus_every_paragraph (.foundationTermination (exemptLedger 60 true))
  | .charitableInstrument => interpretationOf library exemptStatusCode exemptStatusPlan
      .exemptStatus .exemptStatus exemptStatus_every_paragraph (.charitableInstrument (exemptLedger 60 true))
  | .publicCharity => interpretationOf library exemptStatusCode exemptStatusPlan
      .exemptStatus .exemptStatus exemptStatus_every_paragraph (.publicCharity (exemptLedger 60 true))
  | .exemptionAnalysis => interpretationOf library body501Code body501Plan
      .body501 .body501 body501_every_paragraph (.exemptionAnalysis (insurerBody 52501))
  | .campaignIncome => interpretationOf library specialCommunityIncomeCode specialCommunityIncomePlan
      .specialCommunityIncome .specialCommunityIncome specialCommunityIncome_every_paragraph (.campaignIncome (communityExample true))
  | .associationTax => interpretationOf library specialCommunityIncomeCode specialCommunityIncomePlan
      .specialCommunityIncome .specialCommunityIncome specialCommunityIncome_every_paragraph (.associationTax (communityExample true))
  | .incomeTrade => interpretationOf library exemptUBITCode exemptUBITPlan
      .exemptUBIT .exemptUBIT exemptUBIT_every_paragraph (.incomeTrade (trade2025 false))
  | .activityTrade => interpretationOf library exemptUBITCode exemptUBITPlan
      .exemptUBIT .exemptUBIT exemptUBIT_every_paragraph (.activityTrade (trade2025 false))
  | .financeTrade => interpretationOf library exemptUBITCode exemptUBITPlan
      .exemptUBIT .exemptUBIT exemptUBIT_every_paragraph (.financeTrade (trade2025 false))
  | .privateIssue => interpretationOf library exemptIssuesCode exemptIssuesPlan
      .exemptIssues .exemptIssues exemptIssues_every_paragraph (.privateIssue (launchIssue 5))
  | .purposeFacility => interpretationOf library exemptIssuesCode exemptIssuesPlan
      .exemptIssues .exemptIssues exemptIssues_every_paragraph (.purposeFacility (launchIssue 5))
  | .financeHome => interpretationOf library mortgageRevenueCode mortgageRevenuePlan
      .mortgageRevenue .mortgageRevenue mortgageRevenue_every_paragraph (.financeHome (ownerMortgage 5000))
  | .smallProjects => interpretationOf library municipalCreditsCode municipalCreditsPlan
      .municipalCredits .municipalCredits municipalCredits_every_paragraph (.smallProjects (borrowedBond 450001))
  | .charityBorrowing => interpretationOf library municipalCreditsCode municipalCreditsPlan
      .municipalCredits .municipalCredits municipalCredits_every_paragraph (.charityBorrowing (borrowedBond 450001))
  | .volumeLimits => interpretationOf library capAndApprovalCode capAndApprovalPlan
      .capAndApproval .capAndApproval capAndApproval_every_paragraph (.volumeLimits (renewalAllocation 2022))
  | .issueConditions => interpretationOf library capAndApprovalCode capAndApprovalPlan
      .capAndApproval .capAndApproval capAndApproval_every_paragraph (.issueConditions (renewalAllocation 2022))
  | .arbitragePayments => interpretationOf library arbitrageReviewCode arbitrageReviewPlan
      .arbitrageReview .arbitrageReview arbitrageReview_every_paragraph (.arbitragePayments (constructionBond (some 100)))
  | .requirements149 => interpretationOf library municipalReportingCode municipalReportingPlan
      .municipalReporting .municipalReporting municipalReporting_every_paragraph (.requirements149 (spaceGuarantee 5))
  | .afterIssuance => interpretationOf library municipalReportingCode municipalReportingPlan
      .municipalReporting .municipalReporting municipalReporting_every_paragraph (.afterIssuance (spaceGuarantee 5))
  | .healthPlan61000 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61000 (winterInsurance 1))
  | .healthPlan61005 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61005 (winterInsurance 1))
  | .healthPlan61010 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61010 (winterInsurance 1))
  | .healthPlan61015 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61015 (winterInsurance 1))
  | .healthPlan61020 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61020 (winterInsurance 1))
  | .healthPlan61023 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61023 (winterInsurance 1))
  | .healthPlan61025 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61025 (winterInsurance 1))
  | .healthPlan61030 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61030 (winterInsurance 1))
  | .healthPlan61045 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61045 (winterInsurance 1))
  | .healthPlan61050 => interpretationOf library stateMandateReviewCode stateMandateReviewPlan
      .stateMandateReview .stateMandateReview stateMandateReview_every_paragraph (.healthPlan61050 (winterInsurance 1))
  | .housingInsurer12207 => interpretationOf library insurerAllowancesCode insurerAllowancesPlan
      .insurerAllowances .insurerAllowances insurerAllowances_every_paragraph (.housingInsurer12207 (carrierAwards .application))
  | .housingInsurer12206A => interpretationOf library insurerAllowancesCode insurerAllowancesPlan
      .insurerAllowances .insurerAllowances insurerAllowances_every_paragraph (.housingInsurer12206A (carrierAwards .application))
  | .housingInsurer12206B => interpretationOf library insurerAllowancesCode insurerAllowancesPlan
      .insurerAllowances .insurerAllowances insurerAllowances_every_paragraph (.housingInsurer12206B (carrierAwards .laterTrade))
  | .housingInsurer12206C => interpretationOf library insurerAllowancesCode insurerAllowancesPlan
      .insurerAllowances .insurerAllowances insurerAllowances_every_paragraph (.housingInsurer12206C (carrierAwards .fixedRate))

def catalog : List Code := [
  .qualifyElection, .selectElection, .effectElection, .chosenSYear, .preEnactmentChoice,
  .memberItems, .memberBasis, .memberDraws, .sCorporateInteraction, .sBenefitOwnership,
  .sCrossBorder, .sEntryGain, .sPassiveIncome, .sProRataAndWindow, .farmerQualification,
  .scopeOfIssuer, .paidDuringWindow, .redeemedCertificates, .taxableToMember, .cooperativeAgreements,
  .designateRegion, .eligibleCensus, .regionOfficials, .regionalIssue, .regionalExpense,
  .regionalReplacement, .regionalOperator, .regionalProperty, .regionalGuidance, .groupMeasures,
  .groupChains, .groupCross, .groupApportion, .groupEarningsCap, .controlByStock,
  .financialAssets, .fundParticipant, .institutionReserves, .accountsWithdrawable, .savingsSeparateLife,
  .alienGrossBeforeTreaties, .alienCostRecovery, .alienQualifyingReturn, .businessThroughEntity, .alienOnIsland,
  .communityNonresident, .internationalPublicService, .alienCreditBasket, .pacificIncome, .islandSplit,
  .puertoRicoExclusion, .territoryLocalRelief, .residencyOfIslands, .ownResources, .mineralRate,
  .mineDevelopment, .priorExploration, .wellLimit, .foreignIndividualCharge, .foreignEntityCharge,
  .connectedEntityCharge, .nonresidentCarrier, .foreignIncomeCross, .transportCents, .sourceCollection,
  .corporateCollection, .organizationalCollection, .oneTaxCollection, .assetFIRPTA, .priceFIRPTA,
  .pricePartnershipAgent, .fxAsset, .operatingProfits, .lostCharity, .welfarePlan,
  .socialApplication, .foundationTermination, .charitableInstrument, .publicCharity, .exemptionAnalysis,
  .campaignIncome, .associationTax, .incomeTrade, .activityTrade, .financeTrade,
  .privateIssue, .purposeFacility, .financeHome, .smallProjects, .charityBorrowing,
  .volumeLimits, .issueConditions, .arbitragePayments, .requirements149, .afterIssuance,
  .healthPlan61000, .healthPlan61005, .healthPlan61010, .healthPlan61015, .healthPlan61020,
  .healthPlan61023, .healthPlan61025, .healthPlan61030, .healthPlan61045, .healthPlan61050,
  .housingInsurer12207, .housingInsurer12206A, .housingInsurer12206B, .housingInsurer12206C]
end TaxLaw.BusinessCreditsElectingSLaw

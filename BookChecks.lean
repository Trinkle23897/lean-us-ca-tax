import Registered
import TaxLaw.BookVerification
namespace BookChecks
open TaxLaw.BookVerification TaxLaw.Evidence
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable def usChapter51 : Chapter where
  required := Required.usChapter51Body
  programs := [
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .spiritTax) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .spiritScope) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .removalPurpose) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .spiritLien) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .distillerPerson) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .removalAssessment) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .alcoholMethod) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .spiritShortage) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .ingredientRate) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .caseCost) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .wineLevy) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .productAllowance) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .taxpayerForWine) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .returnedWine) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .wineRegulationUS5045) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .beerLevy) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .beerScope) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .breweryExemption) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .beerCollection) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_5055) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .beerRecoveries) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .periodicAlcoholTax) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .taxExportReturns) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .beverageDisaster) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_5065) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .diplomaticEntry) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .rateDenial) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_5068) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .equipmentNotice) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_5102) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byUS_5111) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_5112) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_5113) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .flavorDeduction) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .wholesaleBooks) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .retailBooks) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .preserveRecords) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .registerDealerUS5124) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .industrialPackage) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .sourceRestriction) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .spiritEstablishment) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .registrationInfoUS5172) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .producerBond) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .exportSecurity) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .replaceSurety) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .securityReferences) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .coveredSite) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .setupRegistration) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .producerSign) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .fuelOperatingPermit) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .dealerReferralUS5182) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .regulatedOperation) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5202) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .officerAccess) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .officialMeasurement) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .containerMark) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .spiritRecords) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .productionEntry) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5212) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5213) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .withdrawalClass) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .bondedReturn) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5216) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .operatingNotice) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .materialAuthority) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .subsequentGauge) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5231) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .bulkSpiritImport) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5235) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5236) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5241) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5242) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5243) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .industrialReferences) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .userLicensing) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .useSecurity) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .authorizedArticles) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5274) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byUS_5275) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .dispositionReports) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .saleContainer) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .holdUS5311) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .institutionExperiment) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5313) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .territoryAlcohol) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .authorizedCellar) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5352) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5353) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5354) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5355) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5356) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5357) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5361) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .cellarRemoval) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5363) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5364) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5365) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5366) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5367) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .cellarIdentification) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5369) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .lostInCellar) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5371) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5372) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .cellarWineSpirit) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5381) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .naturalCellar) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .grapeLimits) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .berryLimits) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .extraSweet) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .specialFormula) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .farmWine) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .geographicName) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5391) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .wineTerminology) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .brewerBond) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .breweryPremises) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .breweryCitations) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .brewerUseUS5411) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .markRequirementUS5412) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5413) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .beerTransfer) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .breweryRecords) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5416) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5417) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .bulkBeerUS5418) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5501) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .vinegarRegistration) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5503) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .vinegarOperation) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .vinegarTax) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .fruitException) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5512) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .treasuryBonds) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5552) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .assignedRevenue) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5554) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .chapterRecords) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5556) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .revenueProsecution) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5558) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5559) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5560) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5561) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5562) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .spiritsOffenses) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5602) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .documentOffenses) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .containerOffenses) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5605) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5606) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .denaturedOffenses) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .drawbackOffenses) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .seizedGoods) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5610) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5611) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .taxpaidRemaining) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .improperPackage) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5614) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .propertyForfeiture) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .wineOffenses) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5662) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5663) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5671) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5672) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5673) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .beerOffenses) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .dealerLabelUS5675) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .signOffenses) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5682) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5683) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .spiritsArrears) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .liquorAggravation) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .liquorProperty) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_5687) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .liquorDisposal) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .individualDutyUS5690) rfl rfl]
  aligned := rfl
noncomputable def usChapter52 : Chapter where
  required := Required.usChapter52Body
  programs := [
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoRates) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoScope) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoCollection) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoRelease) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoLoss) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .drawbackUS5706) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .leafDisaster) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoBond) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoApplicant) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoPermit) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readUS_5721) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readUS_5722) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoLabels) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoSiteTax) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoSpecialPayment) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoSpecialPlaces) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .localRightsUS5734) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readUS_5741) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .removedTobacco) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .markFraudUS5752) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .domesticSaleBarUS5753) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .exportTobacco) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoAssessment) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .tobaccoProceeding) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .seizedTobacco) rfl rfl]
  aligned := rfl
noncomputable def usChapter53 : Chapter where
  required := Required.usChapter53Body
  programs := [
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Occupation) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .registryUS5802) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53TransferTax) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Approval) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53MakingTax) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readUS_5822) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Registry) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Identity) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readUS_5843) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Import) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Scope) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .consistentUS5846) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readUS_5847) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Evidence) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readUS_5849) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53BusinessExemption) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53EventExemption) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53LocalAgency) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_5854) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Violation) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .maximaUS5871) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .chapter53Forfeiture) rfl rfl]
  aligned := rfl
noncomputable def usChapter54 : Chapter where
  required := Required.usChapter54Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .unequalAcquisition) rfl rfl]
  aligned := rfl
noncomputable def usChapter55 : Chapter where
  required := Required.usChapter55Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .acquiredDamages) rfl rfl]
  aligned := rfl
noncomputable def usElection : Chapter where
  required := Required.usElectionBody
  programs := [
    install (Registered.SectionDecisions.everyParagraph .readUS_9001) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketTerms) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketEligible) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketEntitled) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketCertificate) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketPayment) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketAudit) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .conventionSunset) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketReport) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketProceeding) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketReview) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .ticketSanctions) rfl rfl]
  aligned := rfl
noncomputable def usPrimary : Chapter where
  required := Required.usPrimaryBody
  programs := [
    install (Registered.SectionDecisions.everyParagraph .readUS_9031) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationTerms) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationEligible) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationPay) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .campaignPersonal) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationCertificate) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationAccount) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationAudit) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationReport) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationProceedings) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationReview) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .nominationSanctions) rfl rfl]
  aligned := rfl
noncomputable def usChapter91 : Chapter where
  required := Required.usChapter91Body
  programs := [
    install (Registered.SectionDecisions.everyParagraph .readUS_8001) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .selectCommittee) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_8003) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .staffUS8004) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .paidUS8005) rfl rfl]
  aligned := rfl
noncomputable def usChapter92 : Chapter where
  required := Required.usChapter92Body
  programs := [
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .committeeProceedings) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .committeeDuties) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .directCommitteeData) rfl rfl]
  aligned := rfl
noncomputable def usChapter98 : Chapter where
  required := Required.usChapter98Body
  programs := [
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .disabilityTrust) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .airportBudget) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .roadTransfers) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .fishBudget) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .portBudget) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .inlandWorks) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .superDisbursement) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .leakingTankBudget) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .oilDisbursement) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .injuryTrust) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .outcomesTrust) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_9601) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .investTrust) rfl rfl]
  aligned := rfl
noncomputable def usChapter99 : Chapter where
  required := Required.usChapter99Body
  programs := [
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .mineActors) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .combinedTrustees) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .combinedBenefitBudget) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .minePremium) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .mineTransfers) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .minerAssignment) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .minerPenalty) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .exclusiveCoalUS9708) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .employerMinerPlan) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .alternativeMinerPlan) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .coalClaims) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .disregardUS9722) rfl rfl]
  aligned := rfl
noncomputable def usHealthPlans : Chapter where
  required := Required.usHealthPlansBody
  programs := [
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .planEntryPeriods) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .entryDecisions) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .groupRenewal) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .deliveryProtection) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .mentalParityLaw) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .leaveContinuity) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .incorporatedMarketReform) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .servicePayment) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .flightPayment) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .continueCare) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .priceComparisonsUS9819) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .listingError) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .specialistChoice) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .airUsageYear) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .noGags) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .annualCostSurvey) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .managerDisclosure) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .reimbursementClassification) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .groupPlanVocabulary) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .regulateUS9833) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byUS_9834) rfl rfl]
  aligned := rfl
noncomputable def usPenal : Chapter where
  required := Required.usPenalBody
  programs := [
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byUS_7201) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7202) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byUS_7203) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readUS_7204) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7205) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7206) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7207) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7208) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7209) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7210) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7211) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7212) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7213) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7213A) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7214) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7215) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7216) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7217) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7231) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7232) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .priceLevyUS7261) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .taxStillDueUS7262) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .taxableGoodsUS7268) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .estateMaterialsUS7269) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7270) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7271) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7272) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7273) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .revenueOffense7275) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .relatedProperty) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7302) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .fraudulentProperty) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .fraudulentDrawbackUS7304) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .seizureUS7321) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .custodyUS7322) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .forfeitureAction) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .perishableSale) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .smallForfeiture) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .customsReliefUS7327) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .forfeitureRoutes) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .fraudSale) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .entryRefusalsUS7342) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .corporatePersonUS7343) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .revenueOfficerUS7344) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .passportAction) rfl rfl]
  aligned := rfl
noncomputable def usProceedings : Chapter where
  required := Required.usProceedingsBody
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7401) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .districtMatter) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .districtLien) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .unpaidEstateUS7404) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .suit) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .suitProceedsUS7406) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .preparerInjunction) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .promoterInjunction) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .politicalInjunction) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .enforcementVenue) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .restraintBar) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .refundCourtCase) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .officialRefund) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7424) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .publicLienSale) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .nondebtorRelief) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .preparerProofUS7427) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .organizationPetition) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .immediateJudicialReview) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .federalTaxCosts) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .damagesForDisclosure) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .unreleasedLienDamages) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .damagesAgainstIRS) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .damagesAgainstContractor) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .fraudInformationCase) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .improperTrade) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .workerPetition) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .actionLinks) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7441) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .grantJurisdictionUS7442) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .judicialMembers) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .specialAssignments) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .judicialQuorum) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .sitAtUS7445) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7446) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .regularJudicialPay) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .specialJudicialPay) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .taxJudicialSurvivors) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .petitionOffice) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7452) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .evidenceRulesUS7453) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .fraudPetitionProof) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7455) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .witnessTestimony) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .witnessPayment) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .hearingNoticeUS7458) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .deficiencyRecordOrder) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .divisionReportReview) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .publicRecordOrder) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .publishedProofUS7462) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .smallProcedure) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7464) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .transfereeEvidence) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .judicialInquiry) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .administrativeAuthorityUS7470) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .conferenceFee) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .courtPersonnel) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .spendingUS7472) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_7473) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .recordChargeUS7474) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .annualPracticeFee) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .retirementPetition) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .giftPetition) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .interestPetition) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .estatePaymentPetition) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .finalityOfAppeal) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .appealVenue) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byUS_7483) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .changeSecretaryUS7484) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .stayingSecurity) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byUS_7486) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .securityLinks) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .credibleProof) rfl rfl]
  aligned := rfl
noncomputable def usMiscProcedures : Chapter where
  required := Required.usMiscProceduresBody
  programs := [
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .trustMoney) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .deemedDelivery) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[91]'(by decide +kernel))) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .roundingUS7504) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .personalPropertyResale) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .governmentLand) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .bankAbatement) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[94]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[97]'(by decide +kernel))) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .postalExpenseUS7509) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_7510) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .separateTrustDeposit) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .filmReproduction) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .treasurySealUS7514) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .courseUS7516) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .appraisalReply) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .qualifiedShipFunds) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .section444Deposit) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .remainderFactor) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .interviewGuarantees) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .noticeDetails) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .federalBudgetGraphs) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readUS_7524) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .advisorCommunications) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .clinicGrants) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .volunteerGrants) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .historicalAdvance) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .advance2021) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .serviceFees) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .identityNotices) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .islandEarnedCredit) rfl rfl]
  aligned := rfl
noncomputable def usSummons : Chapter where
  required := Required.usSummonsBody
  programs := [
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .districtSurvey) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .revenueExamination) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .noticeService) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .enforceDocument) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .examinationHour) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .taxedPremises) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .officialFinancialAudit) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .soughtRecords) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .witnessCostsIRS) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .churchLimit) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .softwareDuties) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .examinationLinks) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .revenueDistrict) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .treasuryCertification) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .whistleblowerRemedy) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .stateAgencyExpense) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .islandAssessment) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .rumRemittance) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .islandDestination) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .islandIncomeAccount) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .islandReference) rfl rfl]
  aligned := rfl
noncomputable def usEndpointRules : Chapter where
  required := Required.usEndpointRulesBody
  programs := [
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .administerCode) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .oversightVote) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .commissionerDuties) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .staffDirection) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .regulationDates) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .editorialAid) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[33]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[34]'(by decide +kernel))) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .dailyDeposits) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[35]'(by decide +kernel))) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .hardshipOrder) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .payWindow) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .transitionDates) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[32]'(by decide +kernel))) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .tribalHolding) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .concessionLoan) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .tribalFishing) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .inversionGainFloor) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh31 : Chapter where
  required := Required.usLevyCh31Body
  programs := [
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .retailFuel) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .waterwayFuel) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .fractionalFuel) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .heavySale) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .heavySalePrice) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .heavyDesign) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh32 : Chapter where
  required := Required.usLevyCh32Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .guzzlerSales) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .tireDispositions) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .tireDefinitions) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_4073) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .terminalImposition) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .dieselRelief) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .fuelClasses) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .userRecovery) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .mandatoryFuelNumber) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .booksUS4102) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .officerFuelDuty) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .benefitFuelReport) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .exchangedFuel) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .coalDuty) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .doseDuty) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .doseDefined) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .sportDuty) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .anglingGoods) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .leviableCategoryUS4181) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .armsExclusion) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .priceUnderMaker) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .leasedArticle) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .selfMadeUse) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_4219) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .saleRelief) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .saleRegistration) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .saleResumption) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .handicraftUS4225) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_4227) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh33 : Chapter where
  required := Required.usLevyCh33Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .phoneCharge) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .phoneScope) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .phoneRelief) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .phoneSubtotal) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .journeyTax) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .taxablePassage) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .carrierCollections) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .cargoPayment) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .cargoScope) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .aircraftWeight) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .groupAircraft) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_4291) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_4293) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh35 : Chapter where
  required := Required.usLevyCh35Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .wagerBase) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .wagerExempt) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_4403) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .wagerLocation) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_4405) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .occupationTax) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .occupationRegistration) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_4413) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_4414) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .wagerClass) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .continuingProhibitionsUS4422) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .additionalChecksUS4423) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .wagerPrivacy) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh36 : Chapter where
  required := Required.usLevyCh36Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .harborFee) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .coveredPort) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .cruiseFare) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .voyageClass) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .remittedFunds) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .roadPayment) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .heavyWeight) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .mileageRelief) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .roadProcedure) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh37 : Chapter where
  required := Required.usLevyCh37Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .purchases4501) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh38 : Chapter where
  required := Required.usLevyCh38Body
  programs := [
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .oilCharge) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .oilCredit) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .industrialLevy) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .industrialUses) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .substanceLevy) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .listedSubstance) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .ozoneSale) rfl rfl,
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .ozoneRecovery) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh39 : Chapter where
  required := Required.usLevyCh39Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .unregisteredIssue) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh40 : Chapter where
  required := Required.usLevyCh40Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .commencementPayment) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .partnershipUS4902) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .secondLocationUS4903) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_4904) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .successorLicense) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .statePenaltyUS4906) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .federalServiceUS4907) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh41 : Chapter where
  required := Required.usLevyCh41Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .electing) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .nonelected) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh44 : Chapter where
  required := Required.usLevyCh44Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .reitObligation) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .ricObligation) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh45 : Chapter where
  required := Required.usLevyCh45Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .inversionEquity) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh47 : Chapter where
  required := Required.usLevyCh47Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .coordination) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh49 : Chapter where
  required := Required.usLevyCh49Body
  programs := [
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .tanningCharge) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh50 : Chapter where
  required := Required.usLevyCh50Body
  programs := [
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .procurementCharge) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh50A : Chapter where
  required := Required.usLevyCh50ABody
  programs := [
    install (Registered.BusinessCreditsTransactionSurtax.everyParagraph .drugNegotiation) rfl rfl]
  aligned := rfl
noncomputable def usLevyCh65 : Chapter where
  required := Required.usLevyCh65Body
  programs := [
    install (Registered.BusinessCredits.everyParagraph .deemedExcess) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .refundAllocation) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .installmentsUS6403) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .abatementPeriods) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .committeeRefund) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .officerReviewUS6406) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byUS_6407) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .escheatUS6408) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .federalResources) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .tentativeAmounts) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .stockDecline) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .employeeCorrection) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .withholdingRefund) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .serviceOverpaid) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .salesArticleClaims) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .electivePayment) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .assignedCredit) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .taxOnWagerReturn) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .farmGasoline) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .otherGasoline) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .refundAuthorities) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .commodityBurden) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .early6425) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .mixtureQuarter) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .specialFuelUses) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .firstStimulus) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .secondStimulus) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .thirdStimulus) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .tankComponent) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .continuationPremium) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .depositedMatch) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_6434) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .dyedAndRetaxed) rfl rfl]
  aligned := rfl
noncomputable def usDetermination : Chapter where
  required := Required.usDeterminationBody
  programs := [
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .initialNotice) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .authorityUS6202) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[119]'(by decide +kernel))) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .supplementMaterial) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .wageAdjustment) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .fuelExcessAssessment) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .assessmentAuthorities) rfl rfl,
    install (Registered.everyHouseholdParagraph .deficiencyIRS) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .mailDeficiency) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .petitionLimits) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .redetermineMore) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .finalCourtAmount) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .proceduralCrossReferences) rfl rfl,
    install (Registered.everyHouseholdParagraph .centralized) rfl rfl,
    install (Registered.everyHouseholdParagraph .partnerK1) rfl rfl,
    install (Registered.everyHouseholdParagraph .soleVoice) rfl rfl,
    install (Registered.everyHouseholdParagraph .payInAdjustmentYear) rfl rfl,
    install (Registered.everyHouseholdParagraph .pushToPartners) rfl rfl,
    install (Registered.everyHouseholdParagraph .requestAdjustment) rfl rfl,
    install (Registered.everyHouseholdParagraph .noticeDelivery) rfl rfl,
    install (Registered.everyHouseholdParagraph .collection6232) rfl rfl,
    install (Registered.everyHouseholdParagraph .interest6233) rfl rfl,
    install (Registered.everyHouseholdParagraph .petitionCourt) rfl rfl,
    install (Registered.everyHouseholdParagraph .auditLastDay) rfl rfl,
    install (Registered.everyHouseholdParagraph .otherAuditRules) rfl rfl]
  aligned := rfl
noncomputable def usStamps : Chapter where
  required := Required.usStampsBody
  programs := [
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .stampDesign) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .stampProvision) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .stampCustody) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .handlingUS6804) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .redeemStamps) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_6806) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_6807) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .stampChapter) rfl rfl]
  aligned := rfl
noncomputable def usUrgent : Chapter where
  required := Required.usUrgentBody
  programs := [
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .urgentIncome) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .urgentPolitical) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .deficiencyJeopardy) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .jeopardyOtherTax) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .jeopardyBond) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .timeWithdrawnUS6864) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .unknownCashOwner) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .receiverDeficiency) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_6872) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .receiverRemainder) rfl rfl]
  aligned := rfl
noncomputable def usSuccessors : Chapter where
  required := Required.usSuccessorsBody
  programs := [
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .transfereePeriods) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .transfereeCourt) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .actingFiduciary) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .restrainingUS6904) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .executorLiability) rfl rfl]
  aligned := rfl
noncomputable def usLicensing : Chapter where
  required := Required.usLicensingBody
  programs := [
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .foreignCoupons) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .businessRegister) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .registrationRoutes) rfl rfl]
  aligned := rfl
noncomputable def usSecurities : Chapter where
  required := Required.usSecuritiesBody
  programs := [
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .securityForm) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_7102) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .bondRoutes) rfl rfl]
  aligned := rfl
noncomputable def usCollectionLevy : Chapter where
  required := Required.usCollectionLevyBody
  programs := [
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .federalTaxUS6301) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .exciseDueDay) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .disasterDemand) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .contactBar) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .certifiedSupport) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .contractRecovery) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .complianceOutlay) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .commercialPayment) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_6313) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .paymentReceipts) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_6315) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .foreignCurrencyUS6316) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_6317) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .lienReview) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_6321) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_6322) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .securityPriority) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .tenYearPledge) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .enterpriseSecurity) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .specialUsePledge) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .dischargeOptions) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .wrongfulLienError) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .otherLienStatutes) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .hearingLevy) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .levyMaximum) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .refusalAmounts) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_6333) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .exemptionLevy) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .auctionTiming) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .perishableAuction) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .redemptionDeadline) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .deedAfterLevy) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .seizedTitle) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .foreclosureRecord) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_6341) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .collectionDistribution) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .wrongfulReversal) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .levyCitations) rfl rfl]
  aligned := rfl
noncomputable def usSanctions : Chapter where
  required := Required.usSanctionsBody
  programs := [
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .returnAdditions) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .unfiledDeclarations) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .stampCharge) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .federalPeriods) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .underpaid6655) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .requiredDeposits) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_6657) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .insolventPenalty) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .invalidChildElection) rfl rfl,
    install (Registered.everyHouseholdParagraph .ordinaryIRS) rfl rfl,
    install (Registered.everyHouseholdParagraph .reportableShortUS) rfl rfl,
    install (Registered.everyHouseholdParagraph .civilFraud) rfl rfl,
    install (Registered.everyHouseholdParagraph .reasonableDefense) rfl rfl,
    install (Registered.everyHouseholdParagraph .collectPenalty) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .assessableCivil) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .responsibleCharge) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .civilCourtCharge) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readUS_6674) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .fuelExcessPenalty) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .incorrectRefund) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .foreignTrustPenalty) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .foreignExchangeFailure) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .unsupportedCertificate) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .foundationRepeat) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readUS_6685) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readUS_6686) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readUS_6688) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .foreignCreditChange) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readUS_6690) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readUS_6692) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .taxFavoredReports) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .preparedPosition) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .preparerFailure) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .errantAppraisal) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .energyCertification) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .preparerLimit) rfl rfl,
    install (Registered.everyHouseholdParagraph .partnershipMonths) rfl rfl,
    install (Registered.everyHouseholdParagraph .shareholderMonths) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .promotionClaim) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .aidedReturn) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .unfoundedReturn) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .promoterSuit) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .planRecordCharge) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .brokerStatementCharge) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .oidReportingCharge) rfl rfl,
    install (Registered.everyHouseholdParagraph .adviserFailureIRS) rfl rfl,
    install (Registered.everyHouseholdParagraph .missing8886) rfl rfl,
    install (Registered.everyHouseholdParagraph .lateListIRS) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .violations) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .politicalRequestCharge) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .governmentServiceOffer) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .undisclosedTreaty) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .preparerDisclosure) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .contributionNoticePenalty) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .dyedTaxCharge) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .systemPenalty) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .inspectionRefusal) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .displayFailures) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .registrationDays) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .donatedVehicleStatement) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .fuelCompliance) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readUS_6720B) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .assistanceNoticeFailure) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .incorrectAgencyReturn) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .incorrectStatement) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .othersUS6723) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .statementCategories) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .facilityReporting) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .zonePenalty) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .assessmentConsent) rfl rfl]
  aligned := rfl
noncomputable def usRecords : Chapter where
  required := Required.usRecordsBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[111]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def usFilingForm : Chapter where
  required := Required.usFilingFormBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[99]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def usGiftForm : Chapter where
  required := Required.usGiftFormBody
  programs := [
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .file6018) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[73]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def usNonfilingForm : Chapter where
  required := Required.usNonfilingFormBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[112]'(by decide +kernel))) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_6021) rfl rfl]
  aligned := rfl
noncomputable def usDataReporting : Chapter where
  required := Required.usDataReportingBody
  programs := [
    install (Registered.everyHouseholdParagraph .statements6031) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .eachFundUS6032) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .exemptAnnual) rfl rfl,
    install (Registered.everyHouseholdParagraph .federalTrustDetail) rfl rfl,
    install (Registered.everyHouseholdParagraph .federalOwnerDetail) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .estateBasisCopy) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readUS_6036) rfl rfl,
    install (Registered.everyHouseholdParagraph .k1Federal) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .foreignControlReport) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .foreignOwnedReport) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .outboundNotice) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .foreignUSReport) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .foreignAccountAssets) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .assignmentUS6038E) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .transferStatement) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .directPropertyInvestment) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .fringeReport) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .passportNoticeDue) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .largeOverseasGift) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .exitingPerson) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .settlementCorporation) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .insuredWorkforce) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .marketRepayment) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .zoneFundReturn) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .zoneBusinessStatement) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .fiduciaryReferences) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .businessPayee) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .directService) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .dividendReports) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .closingCorporation) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .taxableAcquisition) rfl rfl,
    install (Registered.everyHouseholdParagraph .coopIRS) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .brokerAmounts) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .coveredTransfer) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .organizationBasis) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .officerHolding) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .interestDisclosure) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .pensionReports) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .affectedTrust) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .interestReports) rfl rfl,
    install (Registered.everyHouseholdParagraph .boatIRS) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .benefitUnemployment) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .energyProgramReturn) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .incomeTaxRefund) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .socialPayStatement) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .additionalRailAmounts) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .mortgageReports) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .commercialCash) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .collateralTaken) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .exchangeNotice) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .donationDisposition) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .federalContractNotice) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .royaltyReports) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .dischargeReport) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .careBenefitsLetter) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .purchasesForResale) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .studentPayments) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .providerStatement) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .chargedCareCombination) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .acquisitionPool) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .networkSales) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .governmentSettlement) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .policyStatements) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .earlyCareCopy) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .vehicleBorrower) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .wageDisclosure) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .annualStatement) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .tippedDisclosure) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .healthSupplyNotice) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .largeHealthNotice) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .separatedVesting) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .pensionMergerTime) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .planValuation) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[114]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def usSignatures : Chapter where
  required := Required.usSignaturesBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[102]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[103]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[104]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[105]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[106]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def usFileTime : Chapter where
  required := Required.usFileTimeBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[86]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[87]'(by decide +kernel))) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .due6075) rfl rfl]
  aligned := rfl
noncomputable def usExtensions : Chapter where
  required := Required.usExtensionsBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[89]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def usFilePlace : Chapter where
  required := Required.usFilePlaceBody
  programs := [
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .filingDestination) rfl rfl]
  aligned := rfl
noncomputable def usCampaign : Chapter where
  required := Required.usCampaignBody
  programs := [
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .ballot6096) rfl rfl]
  aligned := rfl
noncomputable def usOtherReports : Chapter where
  required := Required.usOtherReportsBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[113]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[117]'(by decide +kernel))) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .confidentialityReview) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .inspectingExempt) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .conventionSecrecy) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[115]'(by decide +kernel))) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .statisticsRelease) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .identifierNotice) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .determinationDates) rfl rfl,
    install (Registered.everyHouseholdParagraph .adviserUS) rfl rfl,
    install (Registered.everyHouseholdParagraph .listIRS) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .appealNotice) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .overridingTreaty) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .purchasedContribution) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .prisonListDue) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .oilRecordsUS6117) rfl rfl]
  aligned := rfl
noncomputable def usSharedResponsibility : Chapter where
  required := Required.usSharedResponsibilityBody
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .household) rfl rfl]
  aligned := rfl
noncomputable def usPayment : Chapter where
  required := Required.usPaymentBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[90]'(by decide +kernel))) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .payOnDemand) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .employerQuarter) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .agreementPrice) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .postponeTax) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .delayedRemainder) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .anticipatedLoss) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_6165) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .estateFirmPayment) rfl rfl,
    install (Registered.BusinessCreditsSpecialNotices.everyParagraph .recoveredInstallments) rfl rfl]
  aligned := rfl
noncomputable def usLimitations : Chapter where
  required := Required.usLimitationsBody
  programs := [
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .yearsToAssess) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .levyAfterAssessment) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .collectionTolling) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .assessmentCrossSections) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .refundLimitUS) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .adjudicatedRefund) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .deemedReceipt) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .error) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .refundReferences) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .selfEmploymentOverlap) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .prosecutionLimit) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .period) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .criminalReferences) rfl rfl]
  aligned := rfl
noncomputable def usInterest : Chapter where
  required := Required.usInterestBody
  programs := [
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .underpaymentClock) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .interest) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .cashTaxReserve) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .overpaymentClock) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .interestReferences) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .quarterlyRates) rfl rfl,
    install (Registered.BusinessCreditsWineCharacteristics.everyParagraph .dailyCompounding) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .informationUS6631) rfl rfl]
  aligned := rfl
noncomputable def usAgreements : Chapter where
  required := Required.usAgreementsBody
  programs := [
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .closingFederal) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .compromiseFederal) rfl rfl,
    install (Registered.BusinessCreditsRelatedTimeLimits.everyParagraph .appealsProcess) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .falseRecordsUS7124) rfl rfl]
  aligned := rfl
noncomputable def usIntl : Chapter where
  required := Required.usIntlBody
  programs := [
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .inside861) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .outside862) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .mixed863) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .presence864) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .disposed865) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .foreignIndividualCharge) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .alienGrossBeforeTreaties) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .alienCostRecovery) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .alienQualifyingReturn) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .businessThroughEntity) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .alienOnIsland) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .former877) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .mark877A) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_878) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .communityNonresident) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .foreignEntityCharge) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .connectedEntityCharge) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .nonresidentCarrier) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .br884) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .foreignIncomeCross) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .transportCents) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .proclamation891) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .state892) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .internationalPublicService) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .relief894) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .bank895) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .rate896) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .assetFIRPTA) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .close898) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .authorized901) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .replace903) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .ordinary904) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .paidYear905) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .alienCreditBasket) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .oil907) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .deny908) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .suspend909) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .services911) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .foreign912) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .pacificIncome) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .islandSplit) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .puertoRicoExclusion) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .territoryLocalRelief) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .residencyOfIslands) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .shares951) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .tested951A) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .future951B) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .qualified952) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .coverage953) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .classification954) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .quarterly956) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .controlled957) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .chain958) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .accounting959) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .foreignTax960) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .priorCost961) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .individual962) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .branch964) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .deferred965) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .growth970) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .sales971) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .overseas982) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .currency985) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .translated986) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .remit987) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .fxAsset) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .applicable989) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .domestic991) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .status992) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .deals993) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .commission994) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .owners995) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .priority996) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .basis997) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .operations999) rfl rfl]
  aligned := rfl
noncomputable def usDomicile : Chapter where
  required := Required.usDomicileBody
  programs := [
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .decedent2001) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_2002) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .unused2010) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .earlier2012) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .deaths2013) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .country2014) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .residual2015) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .refund2016) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .land2031) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .period2032) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .ruralEstate) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2033) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2034) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2035) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2036) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2037) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2038) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2039) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2040) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2041) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2042) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2043) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2044) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2045) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2046) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .value2051) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2053) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_2054) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2055) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2056) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2056A) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2058) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2101) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2102) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_2103) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2104) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2105) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2106) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2107) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2108) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2201) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_2203) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2204) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_2205) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_2206) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_2207) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2207A) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2207B) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_2208) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_2209) rfl rfl]
  aligned := rfl
noncomputable def usGifts : Chapter where
  required := Required.usGiftsBody
  programs := [
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2501) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2502) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2503) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2504) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2505) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2511) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2512) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2513) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2514) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readUS_2515) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2516) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2518) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .include2519) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2522) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_2523) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .giftCeilingUS2524) rfl rfl]
  aligned := rfl
noncomputable def usValuation : Chapter where
  required := Required.usValuationBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .shares) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .term) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .sale) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .rights) rfl rfl]
  aligned := rfl
noncomputable def usExitGift : Chapter where
  required := Required.usExitGiftBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .receipts) rfl rfl]
  aligned := rfl
noncomputable def usPayroll21 : Chapter where
  required := Required.usPayroll21Body
  programs := [
    install (Registered.BusinessCredits.everyParagraph .annualEmployee) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .collectInEmployment) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .employerTax) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .employerExemption) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .wageCategory) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .federalOffice) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .deemedFicaPayment) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .foreignServiceEstimate) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .stateOffice) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .stateFicaReturn) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .bothSectExempt) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .chapterName) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .sick) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .family) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .increase) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .retention) rfl rfl]
  aligned := rfl
noncomputable def usPayroll22 : Chapter where
  required := Required.usPayroll22Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .employee) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .collection) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .official) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .unionEarnings) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .carrier) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .scope) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .compulsion) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .name) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .account) rfl rfl]
  aligned := rfl
noncomputable def usPayroll23 : Chapter where
  required := Required.usPayroll23Body
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .charge) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .credit) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .experience) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .claim) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .authority) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .work) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .deemed) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .immunity) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .otherEmployer) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .review) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .citation) rfl rfl]
  aligned := rfl
noncomputable def usPayroll23A : Chapter where
  required := Required.usPayroll23ABody
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .recovery) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .coverage) rfl rfl]
  aligned := rfl
noncomputable def usPayroll24 : Chapter where
  required := Required.usPayroll24Body
  programs := [
    install (Registered.BusinessCredits.everyParagraph .wageKind) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .deductFromWages) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .payable) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .publicReturn) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .pension) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .backup) rfl rfl]
  aligned := rfl
noncomputable def usPayroll25 : Chapter where
  required := Required.usPayroll25Body
  programs := [
    install (Registered.BusinessCredits.everyParagraph .collected) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .nondeductibleTax) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .paidWrongChapter) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .delegatedAgent) rfl rfl,
    install (Registered.everyHouseholdParagraph .wageLenderUS) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .placement) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .sales) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .failureToWithhold) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .domesticService) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .certifiedEmployer) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .production) rfl rfl]
  aligned := rfl
noncomputable def usPositions : Chapter where
  required := Required.usPositionsBody
  programs := [
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1231) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .shortBorrow) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .optionDisposition) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .rightEnds) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .securityFuture) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1235) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1236) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1237) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1239) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readUS_1241) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1242) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1243) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1244) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1245) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1248) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1249) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1250) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1252) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1253) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1254) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1255) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .qualifiedContract) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1257) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .returnForTime) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .lockedGain) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .longExposure) rfl rfl]
  aligned := rfl
noncomputable def usDebtIssues : Chapter where
  required := Required.usDebtIssuesBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .redemption) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .dailyOID) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .issueDiscount) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .financeProperty) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .cashMethod) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .issueRecord) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .discountRecovery) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .deferredExpense) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .marketBond) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .shortCoupon) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .billExpense) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .billBasis) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .separateCoupon) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .registeredDebt) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .exemptOriginal) rfl rfl]
  aligned := rfl
noncomputable def usPFIC : Chapter where
  required := Required.usPFICBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .delayed) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .earnings) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .payment) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .election) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .traded) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .company) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .shareholder) rfl rfl]
  aligned := rfl
noncomputable def usFarmOption : Chapter where
  required := Required.usFarmOptionBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .average) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .reopen) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .circumstance) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .finality) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .recompute) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_1341) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .loss) rfl rfl]
  aligned := rfl
noncomputable def usShips : Chapter where
  required := Required.usShipsBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .tonnageTax) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .notional) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .elect) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .operate) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .services) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .excluded) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .credit) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .rollover) rfl rfl]
  aligned := rfl
noncomputable def usEmpower : Chapter where
  required := Required.usEmpowerBody
  programs := [
    install (Registered.BusinessCreditsElectingS.everyParagraph .designateRegion) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .eligibleCensus) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .regionOfficials) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .regionalIssue) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .qualifiedResident) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .employersOfResidents) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .regionalExpense) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .regionalReplacement) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .regionalOperator) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .regionalProperty) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .regionalGuidance) rfl rfl]
  aligned := rfl
noncomputable def usDebtor : Chapter where
  required := Required.usDebtorBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .individual) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .other) rfl rfl]
  aligned := rfl
noncomputable def usTracts : Chapter where
  required := Required.usTractsBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .tract) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .benefits) rfl rfl]
  aligned := rfl
noncomputable def usFirmGroup : Chapter where
  required := Required.usFirmGroupBody
  programs := [
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_1501) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readUS_1502) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .groupMeasures) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .groupChains) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .groupCross) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .groupApportion) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .groupEarningsCap) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .controlByStock) rfl rfl]
  aligned := rfl
noncomputable def usFIRPTA : Chapter where
  required := Required.usFIRPTABody
  programs := [
    install (Registered.BusinessCreditsElectingS.everyParagraph .sourceCollection) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .corporateCollection) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .organizationalCollection) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readUS_1444) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .priceFIRPTA) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .pricePartnershipAgent) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_1461) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_1462) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .oneTaxCollection) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readUS_1464) rfl rfl]
  aligned := rfl
noncomputable def usFATCA : Chapter where
  required := Required.usFATCABody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .institution) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .otherEntity) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .beneficial) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .agent) rfl rfl]
  aligned := rfl
noncomputable def usInsurer : Chapter where
  required := Required.usInsurerBody
  programs := [
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .levy801) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .gross803) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .deduct804) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .special805) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .reserves807) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .holder808) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .method811) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .split812) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .adjoining814) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .carrier816) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .variable817) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .guarantee817a) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .assets818) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .group831) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .normal832) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .surplus833) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .earnings834) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .counsel835) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .foreignCredit841) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .minimum842) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .calendar843) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .adjust845) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .discount846) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .capitalize848) rfl rfl]
  aligned := rfl
noncomputable def usInsuranceDuty : Chapter where
  required := Required.usInsuranceDutyBody
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .insurancePaper) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .foreignPolicyRole) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .ignoredInsurance) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readUS_4374) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .policy) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .plan) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .exclusion) rfl rfl]
  aligned := rfl
noncomputable def usDeferred : Chapter where
  required := Required.usDeferredBody
  programs := [
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code401) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code402) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code402A) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code403) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code404) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code404A) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code406) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code407) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code408) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code408A) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code409) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code409A) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code410) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code411) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code412) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code413) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code414) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code414A) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code415) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code416) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code417) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code418E) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code419) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code419A) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code420) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code421) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code422) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code423) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code424) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code430) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code431) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code432) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code433) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code436) rfl rfl]
  aligned := rfl
noncomputable def usPensions : Chapter where
  required := Required.usPensionsBody
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .shortage) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .employerExcess) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .excessAccounts) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .missedDraws) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .barredDealing) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .welfareDisqualification) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .electedFringes) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .stockSales) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .testFailure) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .stockAllocations) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .returnedPlanAssets) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .cobra) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .insuranceFaults) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .health) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .msaParity) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .pension) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .hsaParity) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .offer) rfl rfl]
  aligned := rfl
noncomputable def usPurpose : Chapter where
  required := Required.usPurposeBody
  programs := [
    install (Registered.BusinessCreditsElectingS.everyParagraph .exemptionAnalysis) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .operatingProfits) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_503) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .lostCharity) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .welfarePlan) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .socialApplication) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .foundationTermination) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .charitableInstrument) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .publicCharity) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_511) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .incomeTrade) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .activityTrade) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .financeTrade) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_515) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .farmerQualification) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readUS_526) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .campaignIncome) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .associationTax) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_529) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_529A) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_530) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_530A) rfl rfl]
  aligned := rfl
noncomputable def usRetention : Chapter where
  required := Required.usRetentionBody
  programs := [
    install (Registered.CorporateEarnings.everyParagraph .accumulatedCharge) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .within532) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .purposeEvidence) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .burden534) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .taxable535) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .shortAccumulation) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .needs537) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .holdingCharge) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .grouped542) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .character543) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .traced544) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .taxable545) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .shortHolding) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .relief547) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .total561) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .permitted562) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .following563) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .carry564) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .consent565) rfl rfl]
  aligned := rfl
noncomputable def usFinance : Chapter where
  required := Required.usFinanceBody
  programs := [
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_581) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .financialAssets) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .fundParticipant) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .institutionReserves) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .accountsWithdrawable) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .thrift593) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .savingsSeparateLife) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .aid597) rfl rfl]
  aligned := rfl
noncomputable def usRegulated : Chapter where
  required := Required.usRegulatedBody
  programs := [
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code851) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code852) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code853) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code853A) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code854) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code855) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code856) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code857) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code858) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code859) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code860) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code860A) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code860B) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code860C) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code860D) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code860E) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code860F) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code860G) rfl rfl]
  aligned := rfl
noncomputable def usFoundationTaxes : Chapter where
  required := Required.usFoundationTaxesBody
  programs := [
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .investment) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .self) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .payout) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .holdings) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .risk) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .expenditure) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .parties) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .trust) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .foreign) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .deal) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .spent) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .excess) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .campaign) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .transfer) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_4959) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .pay) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .second) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .first) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .definition) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .listed) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .distribution) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .advice) rfl rfl,
    install (Registered.BusinessCreditsEmployerFuta.everyParagraph .endowment) rfl rfl]
  aligned := rfl
noncomputable def usCreditB : Chapter where
  required := Required.usCreditBBody
  programs := [
    install (Registered.BusinessCredits.everyParagraph .foreignAllowance) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .olderCar) rfl rfl,
    install (Registered.everyHouseholdParagraph .refillPort) rfl rfl,
    install (Registered.everyHouseholdParagraph .factorySale) rfl rfl]
  aligned := rfl
noncomputable def usCreditC : Chapter where
  required := Required.usCreditCBody
  programs := [
    install (Registered.BusinessCredits.everyParagraph .chapter24Amounts) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .earnedHousehold) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .withholdingAlien) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .fuelPayments) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .coverageMonthSet) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .firstHomeAcquisition) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .premiumAssistance) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .excessReference) rfl rfl]
  aligned := rfl
noncomputable def usCreditD : Chapter where
  required := Required.usCreditDBody
  programs := [
    install (Registered.BusinessCredits.everyParagraph .computedLedger) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .businessVintage) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .alcoholOrigin) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .farmerDiesel) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .aircraftBlend) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .completeResearch) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .projectClaims) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .enhancedOil) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .accessGroup) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .renewableOutput) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .tribalWages) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .employerTipTax) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .designatedTesting) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .newMarkets) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .retirementStartup) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .employerChildcare) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .trackAssignments) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .lowSulfur) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .marginalProduction) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .advancedNuclear) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .fuelCoke) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .efficientResidential) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .rescueTraining) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .farmProtection) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .differentialWages) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .oxideCaptured) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .healthPremium) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .paidFamilyLeave) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .retirementAuto) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .zeroEmissionPower) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .hydrogenMade) rfl rfl,
    install (Registered.everyHouseholdParagraph .fleetCredit) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .producedAndSold) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .electricityIssued) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .transportFuel) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .militaryPlan) rfl rfl]
  aligned := rfl
noncomputable def usCreditE : Chapter where
  required := Required.usCreditEBody
  programs := [
    install (Registered.BusinessCredits.everyParagraph .originalInvestment) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .qualifiedRestoration) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .energyProperty) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .advancedCoalPlant) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .gasificationPlant) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .qualifiedFactory) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .manufacturingPlant) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .electricityBasis) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .leveragedProperty) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .lossOfPropertyUse) rfl rfl]
  aligned := rfl
noncomputable def usCreditF : Chapter where
  required := Required.usCreditFBody
  programs := [
    install (Registered.BusinessCredits.everyParagraph .serviceClass) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .commonPay) rfl rfl]
  aligned := rfl
noncomputable def usTiming : Chapter where
  required := Required.usTimingBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_441) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_442) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_443) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code444) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code446) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code447) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code448) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code451) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code453) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code453A) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code453B) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code454) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code455) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code456) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code457) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code457A) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code458) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code460) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code461) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code464) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code465) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .rent467) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code468) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code468A) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code468B) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code469) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .tenant470) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .method471) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stock472) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .restore473) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .index474) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code475) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code481) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_482) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code483) rfl rfl]
  aligned := rfl
noncomputable def usExtract : Chapter where
  required := Required.usExtractBody
  programs := [
    install (Registered.BusinessCreditsElectingS.everyParagraph .ownResources) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_612) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .mineralRate) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .wellLimit) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .property614) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .mineDevelopment) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .priorExploration) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .forestry631) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .production636) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .shelf638) rfl rfl]
  aligned := rfl
noncomputable def usTwoRates : Chapter where
  required := Required.usTwoRatesBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_15) rfl rfl]
  aligned := rfl
noncomputable def usTrustees : Chapter where
  required := Required.usTrusteesBody
  programs := [
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_641) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_642) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_643) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_644) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_645) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_646) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_651) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_652) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_661) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_662) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_663) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_664) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_665) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_666) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_667) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_668) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_671) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_672) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_673) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_674) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_675) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_676) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_677) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_678) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_679) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_681) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_683) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_684) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_685) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_691) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_692) rfl rfl]
  aligned := rfl
noncomputable def usPartner : Chapter where
  required := Required.usPartnerBody
  programs := [
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readUS_701) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code702) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code703) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code704) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code705) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code706) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code707) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .secUS_708) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code709) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code721) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_722) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_723) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code724) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code731) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code732) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code733) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code734) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code735) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code736) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code737) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_741) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_742) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code743) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code751) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code752) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_753) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readUS_754) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code755) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .code761) rfl rfl]
  aligned := rfl
noncomputable def usSmallFirm : Chapter where
  required := Required.usSmallFirmBody
  programs := [
    install (Registered.BusinessCreditsElectingS.everyParagraph .qualifyElection) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .selectElection) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .effectElection) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .memberItems) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .memberBasis) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .memberDraws) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .sCorporateInteraction) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .sBenefitOwnership) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .sCrossBorder) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .sEntryGain) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .sPassiveIncome) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .sProRataAndWindow) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .chosenSYear) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .preEnactmentChoice) rfl rfl]
  aligned := rfl
noncomputable def usRestructuring : Chapter where
  required := Required.usRestructuringBody
  programs := [
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .dividend301) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .exchange302) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .death303) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .relationship304) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .stock305) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .preferred306) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .rights307) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .asset311) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .profits312) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .character316) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .meaning317) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .constructive) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .exchanged331) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .parent332) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .receipt334) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .realizes336) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .protects337) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .target338) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .winding346) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .issue351) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .shareholder354) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .divide355) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .extra356) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .liens357) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .owner358) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .corporation361) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .issuer362) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .foreign367) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .forms368) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .predecessor381) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .limited382) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .excess383) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .crossed384) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .debt385) rfl rfl]
  aligned := rfl
noncomputable def usStateIssues : Chapter where
  required := Required.usStateIssuesBody
  programs := [
    install (Registered.BusinessCreditsElectingS.everyParagraph .privateIssue) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .purposeFacility) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .financeHome) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .smallProjects) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .charityBorrowing) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .volumeLimits) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .issueConditions) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .arbitragePayments) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .requirements149) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .afterIssuance) rfl rfl]
  aligned := rfl
noncomputable def usFirmSpecial : Chapter where
  required := Required.usFirmSpecialBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .companyItems) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .dividends243) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .source245) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .abroad245a) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .allowed246) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .funded246a) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .trust247) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .organizationUS) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .conversionUS) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .export250) rfl rfl]
  aligned := rfl
noncomputable def usRestrictions : Chapter where
  required := Required.usRestrictionsBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .nondeductible) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .privateUse) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_263) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_263A) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .insuranceFinancing) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_265) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readUS_266) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_267) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .disallowed267A) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .standingCrop) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .us269) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_269A) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .stapled269B) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .us271) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .coalOrIron) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .wastingInterest) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .businessCost) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .disallowTaxes) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .political276) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_277) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .us279) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .homeUse280A) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_280B) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .expenseAdjustments) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readUS_280E) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_280F) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .excess280G) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_280H) rfl rfl]
  aligned := rfl
noncomputable def usTerminals : Chapter where
  required := Required.usTerminalsBody
  programs := [
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .terminal281) rfl rfl]
  aligned := rfl
noncomputable def usPreferences : Chapter where
  required := Required.usPreferencesBody
  programs := [
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .us291) rfl rfl]
  aligned := rfl
noncomputable def usCooperative : Chapter where
  required := Required.usCooperativeBody
  programs := [
    install (Registered.BusinessCreditsElectingS.everyParagraph .scopeOfIssuer) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .paidDuringWindow) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .redeemedCertificates) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .taxableToMember) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .cooperativeAgreements) rfl rfl]
  aligned := rfl
noncomputable def usItemized : Chapter where
  required := Required.usItemizedBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .generalItems) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_162) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_163) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .deductTaxes) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_165) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_166) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_167) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_168) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_169) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_170) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_171) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_172) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_173) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .foreignProject) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .domesticProject) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_175) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .subsidiary176) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .leaseTerm178) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_179) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .sulfur179B) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .refinery179C) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .building179D) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .safety179E) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_180) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .production181) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .profitActivity) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .damage186) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_190) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .mineClaims192) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_193) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_194) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .withdraw194A) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_195) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .terminalDeduction) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .intangibleBasis) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_198) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_199A) rfl rfl]
  aligned := rfl
noncomputable def usIndividualDeductions : Chapter where
  required := Required.usIndividualDeductionsBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .individualItems) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .nonbusinessCosts) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_213) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_216) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .workMove) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_219) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_220) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_221) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .healthSavings) rfl rfl,
    install (Registered.everyHouseholdParagraph .tippedOccupation) rfl rfl,
    install (Registered.everyHouseholdParagraph .premiumWork) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readUS_226) rfl rfl]
  aligned := rfl
noncomputable def usExcluded : Chapter where
  required := Required.usExcludedBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_101) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_102) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_103) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_104) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_105) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_106) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_107) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_108) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byUS_109) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_110) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_111) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_112) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_115) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_117) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_118) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_119) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_121) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_122) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_123) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_125) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_126) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_127) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_128) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .employeeAssistance) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_130) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_131) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_132) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_134) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_135) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_136) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .receivedAssistance) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_138) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_139) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readUS_139A) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_139B) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_139C) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_139D) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_139E) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_139F) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_139G) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readUS_139H) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readUS_139I) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_139J) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .receive) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_139L) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_139M) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_140) rfl rfl]
  aligned := rfl
noncomputable def usIncomeListed : Chapter where
  required := Required.usIncomeListedBody
  programs := [
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .code72) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_73) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_74) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_75) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_77) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_78) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .planTerms) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_80) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_82) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_83) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_84) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_85) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_86) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_87) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readUS_88) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_90) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_91) rfl rfl]
  aligned := rfl
noncomputable def usPersonalMinimum : Chapter where
  required := Required.usPersonalMinimumBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_55) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_56) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_56A) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_57) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_58) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_59) rfl rfl]
  aligned := rfl
noncomputable def usErosion : Chapter where
  required := Required.usErosionBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_59A) rfl rfl]
  aligned := rfl
noncomputable def usMeaning : Chapter where
  required := Required.usMeaningBody
  programs := [
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .defineTerms) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .statutoryLife) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .endowmentTest) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .longCareTests) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .separatePartner) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .publicIncomeRevenue) rfl rfl,
    install (Registered.BusinessCreditsTerritorialCredits.everyParagraph .organizationContract) rfl rfl]
  aligned := rfl
noncomputable def usDependents : Chapter where
  required := Required.usDependentsBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_151) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_152) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_153) rfl rfl]
  aligned := rfl
noncomputable def usPersonalCredits : Chapter where
  required := Required.usPersonalCreditsBody
  programs := [
    install (Registered.BusinessCredits.everyParagraph .serviceCredit) rfl rfl,
    install (Registered.everyHouseholdParagraph .ageOrDisability) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .adopted) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .dependentsAndRefund) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .holder) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .collegeStudy) rfl rfl,
    install (Registered.everyHouseholdParagraph .retirementSavings) rfl rfl,
    install (Registered.everyHouseholdParagraph .efficientDwelling) rfl rfl,
    install (Registered.everyHouseholdParagraph .cleanProperty) rfl rfl,
    install (Registered.everyHouseholdParagraph .drivenPreviously) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .sponsor) rfl rfl,
    install (Registered.BusinessCredits.everyParagraph .personalCeiling) rfl rfl]
  aligned := rfl
noncomputable def usFiling : Chapter where
  required := Required.usFilingBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[69]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[59]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[70]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[63]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[71]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def usIndividualRates : Chapter where
  required := Required.usIndividualRatesBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .rateOne) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .two) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .table3) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_5) rfl rfl]
  aligned := rfl
noncomputable def usIncomeDefinitions : Chapter where
  required := Required.usIncomeDefinitionsBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_61) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_62) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_63) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_64) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byUS_65) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_66) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_67) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_68) rfl rfl]
  aligned := rfl
noncomputable def usCorporationRates : Chapter where
  required := Required.usCorporationRatesBody
  programs := [
    install (Registered.CorporateEarnings.everyParagraph .rate11) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_12) rfl rfl]
  aligned := rfl
noncomputable def usDispositions : Chapter where
  required := Required.usDispositionsBody
  programs := [
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1001) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1011) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1012) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_1013) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1014) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1015) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1016) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1017) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_1019) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_1021) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1023) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_1031) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_1032) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1033) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_1035) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_1036) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_1037) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1038) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1040) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1041) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1042) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1043) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .repurchase1045) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .secUS_1052) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_1053) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readUS_1054) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1055) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1058) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1059) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1059A) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1060) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1061) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1062) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1063) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1091) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1092) rfl rfl]
  aligned := rfl
noncomputable def usStock : Chapter where
  required := Required.usStockBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .shares1202) rfl rfl]
  aligned := rfl
noncomputable def usAssets : Chapter where
  required := Required.usAssetsBody
  programs := [
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1221) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1222) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1223) rfl rfl]
  aligned := rfl
noncomputable def usLoss : Chapter where
  required := Required.usLossBody
  programs := [
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1211) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1212) rfl rfl]
  aligned := rfl
noncomputable def usMinimum : Chapter where
  required := Required.usMinimumBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .secUS_53) rfl rfl]
  aligned := rfl
noncomputable def usSelfEmployment : Chapter where
  required := Required.usSelfEmploymentBody
  programs := [
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1401) rfl rfl,
    install (Registered.IncomeDeductionsFamilyContributions.everyParagraph .secUS_1402) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .selfEmployed) rfl rfl]
  aligned := rfl
noncomputable def usInvestment : Chapter where
  required := Required.usInvestmentBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .taxedInvestments) rfl rfl]
  aligned := rfl
noncomputable def usSkipping : Chapter where
  required := Required.usSkippingBody
  programs := [
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .imposition) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .product) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .payer) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .transfer) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .occasion) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .skipPerson) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .distribution) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .termination) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .direct) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .property) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .power) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .priority) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .rate) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .ratio) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .placement) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .party) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .successive) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .later) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .procedure) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .report) rfl rfl,
    install (Registered.BusinessCreditsWithholdOnPayments.everyParagraph .oversight) rfl rfl]
  aligned := rfl
noncomputable def usRemaining0 : Chapter where
  required := Required.usRemaining0Body
  programs := [
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .excise4999) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readUS_9500) rfl rfl]
  aligned := rfl
noncomputable def us : List Chapter := [usChapter51,
  usChapter52,
  usChapter53,
  usChapter54,
  usChapter55,
  usElection,
  usPrimary,
  usChapter91,
  usChapter92,
  usChapter98,
  usChapter99,
  usHealthPlans,
  usPenal,
  usProceedings,
  usMiscProcedures,
  usSummons,
  usEndpointRules,
  usLevyCh31,
  usLevyCh32,
  usLevyCh33,
  usLevyCh35,
  usLevyCh36,
  usLevyCh37,
  usLevyCh38,
  usLevyCh39,
  usLevyCh40,
  usLevyCh41,
  usLevyCh44,
  usLevyCh45,
  usLevyCh47,
  usLevyCh49,
  usLevyCh50,
  usLevyCh50A,
  usLevyCh65,
  usDetermination,
  usStamps,
  usUrgent,
  usSuccessors,
  usLicensing,
  usSecurities,
  usCollectionLevy,
  usSanctions,
  usRecords,
  usFilingForm,
  usGiftForm,
  usNonfilingForm,
  usDataReporting,
  usSignatures,
  usFileTime,
  usExtensions,
  usFilePlace,
  usCampaign,
  usOtherReports,
  usSharedResponsibility,
  usPayment,
  usLimitations,
  usInterest,
  usAgreements,
  usIntl,
  usDomicile,
  usGifts,
  usValuation,
  usExitGift,
  usPayroll21,
  usPayroll22,
  usPayroll23,
  usPayroll23A,
  usPayroll24,
  usPayroll25,
  usPositions,
  usDebtIssues,
  usPFIC,
  usFarmOption,
  usShips,
  usEmpower,
  usDebtor,
  usTracts,
  usFirmGroup,
  usFIRPTA,
  usFATCA,
  usInsurer,
  usInsuranceDuty,
  usDeferred,
  usPensions,
  usPurpose,
  usRetention,
  usFinance,
  usRegulated,
  usFoundationTaxes,
  usCreditB,
  usCreditC,
  usCreditD,
  usCreditE,
  usCreditF,
  usTiming,
  usExtract,
  usTwoRates,
  usTrustees,
  usPartner,
  usSmallFirm,
  usRestructuring,
  usStateIssues,
  usFirmSpecial,
  usRestrictions,
  usTerminals,
  usPreferences,
  usCooperative,
  usItemized,
  usIndividualDeductions,
  usExcluded,
  usIncomeListed,
  usPersonalMinimum,
  usErosion,
  usMeaning,
  usDependents,
  usPersonalCredits,
  usFiling,
  usIndividualRates,
  usIncomeDefinitions,
  usCorporationRates,
  usDispositions,
  usStock,
  usAssets,
  usLoss,
  usMinimum,
  usSelfEmployment,
  usInvestment,
  usSkipping,
  usRemaining0]
theorem usInventory : (programs us).map Program.anchor = Required.usBody :=
  same_order us
theorem usAt (i : Nat) (a : Anchor) :
    Required.usBody[i]? = some a ↔
    ∃ p, (programs us)[i]? = some p ∧ p.anchor = a ∧ Guarantees p :=
  at_index us i a
noncomputable def caLast30x1 : Chapter where
  required := Required.caLast30x1Body
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30001) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_30002) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_30003) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .unpaidCA30005) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30005_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .saleCA30006) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30008) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .useCA30009) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .personCA30010) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30011) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .dealerCA30012) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_30013) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30014) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .unitCA30015) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30016) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .basisCA30017) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30018) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .importerCA30019) rfl rfl]
  aligned := rfl
noncomputable def caLast30x10x1 : Chapter where
  required := Required.caLast30x10x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca30451) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca30452) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .recordsCA30453) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30454) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca30455) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30455x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30456) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30457x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30457x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30457) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30457x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30457x4) rfl rfl]
  aligned := rfl
noncomputable def caLast30x11 : Chapter where
  required := Required.caLast30x11Body
  programs := [
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30461) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30461_6) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30462_1) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30462) rfl rfl]
  aligned := rfl
noncomputable def caLast30x12 : Chapter where
  required := Required.caLast30x12Body
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .reportCA30471) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .fraudulentCA30472) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30473) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30473_5) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30474_1) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30474) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30474_5) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30475) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .machineCA30476) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .generalCA30477) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .purchasesCA30478) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .revokeSalesPermitsCA30479) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30480) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .limitationCA30481) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30482) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca30483) rfl rfl]
  aligned := rfl
noncomputable def caLast30x2 : Chapter where
  required := Required.caLast30x2Body
  programs := [
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_30101) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30101_7) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30102) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30102_5) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30103) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30103_5) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30104) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30105) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30105_5) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30106) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30107) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30108) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .presumedCA30109) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .exemptionClaimCA30110) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30111) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30121) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30122) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30123) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30124) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .supplementCA30125) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .annualCA30126) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .cigaretteEffect) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .inventoryCA30129) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .amendCA30130) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30130_50) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30130_51) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30130_52) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30130_53) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30130_54) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30130_55) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30130_56) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30130_57) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30130_58) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30131_1) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30131) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30131_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .trustCA30131_3) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .tobaccoFund30131_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .annualCA30131_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .inventoryCA30131_6) rfl rfl]
  aligned := rfl
noncomputable def caLast30x3 : Chapter where
  required := Required.caLast30x3Body
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30140x1) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30140) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30141) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30142) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30143) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30144) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30146) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30147) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30148) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30149) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30151) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30155) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30156) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30157) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30158) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30159) rfl rfl]
  aligned := rfl
noncomputable def caLast30x4 : Chapter where
  required := Required.caLast30x4Body
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .paymentCA30161) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30162) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30163) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .machineCA30164) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .manufacturerListing30165_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .alternativeCA30165) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .manufacturerListing30165_2) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30166_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .paidCA30166) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .marginCA30167) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30168) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .signatoryCA30169) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .maySuspendCA30170) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .additionCA30171) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca30172) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .determineCA30173) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30174) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30175) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30176_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .unusedCA30176) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_30176_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .damagedCA30177) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .manufacturerListing30177_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .exportPeriodCA30178_1) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30178) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_30178_2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30178x3) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30179x1) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30179) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .exceptionCA30180) rfl rfl]
  aligned := rfl
noncomputable def caLast30x8 : Chapter where
  required := Required.caLast30x8Body
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .documentationCA30431) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .documentationCA30432) rfl rfl]
  aligned := rfl
noncomputable def caLast30x9 : Chapter where
  required := Required.caLast30x9Body
  programs := [
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30435) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30436) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30437) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .recoverCA30438) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .findingCA30439) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .suitCA30440) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .depositCA30441) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .actionCA30442) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .serveCA30443) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .answerCA30444) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .defaultCA30445) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .hearingCA30446) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .standingCA30447) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_30448) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .stampsInspection30449) rfl rfl]
  aligned := rfl
noncomputable def caLast33 : Chapter where
  required := Required.caLast33Body
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_31201) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise31202) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_31203) rfl rfl]
  aligned := rfl
noncomputable def caLast34x1 : Chapter where
  required := Required.caLast34x1Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32001) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .termsCA32002) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32003) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .definedTaxCA32004) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32005) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_32006) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32007) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32010) rfl rfl]
  aligned := rfl
noncomputable def caLast34x10x1 : Chapter where
  required := Required.caLast34x10x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca32451) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_32452_1) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32452) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .booksCA32453) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca32454) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca32455) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca32455x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca32456) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32457_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_32457) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32457_2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32458x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32458x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32458) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32458x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32458x4) rfl rfl]
  aligned := rfl
noncomputable def caLast34x11 : Chapter where
  required := Required.caLast34x11Body
  programs := [
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .primaryFundCA32501) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .transferCA32502) rfl rfl]
  aligned := rfl
noncomputable def caLast34x12 : Chapter where
  required := Required.caLast34x12Body
  programs := [
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .specifiedCA32551) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_32552) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .divertCA32553) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .otherCA32554) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .felonyCA32555) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_32556) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .unpaidCA32557) rfl rfl]
  aligned := rfl
noncomputable def caLast34x2 : Chapter where
  required := Required.caLast34x2Body
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .passingThroughCA32051) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32052) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32053) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32054) rfl rfl]
  aligned := rfl
noncomputable def caLast34x3 : Chapter where
  required := Required.caLast34x3Body
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32101) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32102) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32103) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32104) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32106) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32107) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32109) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32110) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32111) rfl rfl]
  aligned := rfl
noncomputable def caLast34x4 : Chapter where
  required := Required.caLast34x4Body
  programs := [
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32151) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_32152) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32171) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32172) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32173) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32174) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32175) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32176) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32177_5) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32178) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32179) rfl rfl]
  aligned := rfl
noncomputable def caLast34x5 : Chapter where
  required := Required.caLast34x5Body
  programs := [
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32201) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32202) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_32203) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32211) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32212) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32213) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32214) rfl rfl]
  aligned := rfl
noncomputable def caLast34x6 : Chapter where
  required := Required.caLast34x6Body
  programs := [
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32220) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32221) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32222) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_32223) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .surtaxFundCA32230) rfl rfl]
  aligned := rfl
noncomputable def caLast35 : Chapter where
  required := Required.caLast35Body
  programs := [
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34010) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34011_01) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34011_1) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34011_2) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34011A) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34011B) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34012_1) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34012_2) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34012A) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34012B) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34012_3) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .commercialSchedule34012_5) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34013_1) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34013) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34014_1) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34014) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34015_1) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34015_2) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34015) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34015_3) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34016) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_34017) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .regulatedBudget34018) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .regulatedBudget34019_01) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .regulatedBudget34019_1) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .regulatedBudget34019) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_34019_5) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .regulatedBudget34020_1) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_34020) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .cumulativeCA34021) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .retailInspection34021_5) rfl rfl]
  aligned := rfl
noncomputable def caLast36 : Chapter where
  required := Required.caLast36Body
  programs := [
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise35001) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .connectionsCA35002) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise35003) rfl rfl]
  aligned := rfl
noncomputable def caLast38x1 : Chapter where
  required := Required.caLast38x1Body
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_38101) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38101_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .meaningCA38102) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .areaCA38103_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .treesCA38103) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38104) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_38105) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .personsCA38106) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38108) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38109) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_38110) rfl rfl]
  aligned := rfl
noncomputable def caLast38x10 : Chapter where
  required := Required.caLast38x10Body
  programs := [
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .remitCA38901) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38903) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38904) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38905_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .spendingCA38908) rfl rfl]
  aligned := rfl
noncomputable def caLast38x2 : Chapter where
  required := Required.caLast38x2Body
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_38115) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38116) rfl rfl]
  aligned := rfl
noncomputable def caLast38x3 : Chapter where
  required := Required.caLast38x3Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38202) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .certifyCA38203) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38204) rfl rfl]
  aligned := rfl
noncomputable def caLast38x4 : Chapter where
  required := Required.caLast38x4Body
  programs := [
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .registerCA38351) rfl rfl]
  aligned := rfl
noncomputable def caLast38x8 : Chapter where
  required := Required.caLast38x8Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38701) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38702) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .booksCA38703) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .examineCA38704) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .protectedCA38705) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .assessorCA38706) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca38707) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca38708) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca38800) rfl rfl]
  aligned := rfl
noncomputable def caLast38x9 : Chapter where
  required := Required.caLast38x9Body
  programs := [
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .omittedCA38801) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .fraudCA38802) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_38803) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_38804) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .preclusionCA38805) rfl rfl]
  aligned := rfl
noncomputable def caLast39x1 : Chapter where
  required := Required.caLast39x1Body
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40001) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_40002) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40003) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .personsCA40004) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40005) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40006) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .saleCA40007) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .consumptionCA40008) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .consumerCA40009) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower40010) rfl rfl]
  aligned := rfl
noncomputable def caLast39x2 : Chapter where
  required := Required.caLast39x2Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower40016) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40018) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40019_1) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40019) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .noticeCA40020) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .debtCA40021) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40022) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower40023) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40024) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .billingStart) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40035) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .utilityDeposit) rfl rfl]
  aligned := rfl
noncomputable def caLast39x3 : Chapter where
  required := Required.caLast39x3Body
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40041) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40041_5) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40043) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40044) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_40045) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_40046) rfl rfl]
  aligned := rfl
noncomputable def caLast39x7x1 : Chapter where
  required := Required.caLast39x7x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca40171) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .registersCA40172) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .readingsCA40173) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .examCA40174) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .supplementCA40175) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40176) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca40177x1) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca40177x2) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca40177) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_40177_3) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_40177_4) rfl rfl]
  aligned := rfl
noncomputable def caLast39x7x2 : Chapter where
  required := Required.caLast39x7x2Body
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40181) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower40182) rfl rfl]
  aligned := rfl
noncomputable def caLast39x7x3 : Chapter where
  required := Required.caLast39x7x3Body
  programs := [
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .reportsCA40186) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_40187) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_40188) rfl rfl]
  aligned := rfl
noncomputable def caLast39x7x4 : Chapter where
  required := Required.caLast39x7x4Body
  programs := [
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .evidenceCA40191) rfl rfl]
  aligned := rfl
noncomputable def caLast40x1 : Chapter where
  required := Required.caLast40x1Body
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_41001) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_41002) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41003) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_41004) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_41005) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .publicAgencyCA41006) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41007_1) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41007_2) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41007) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41007_3) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .purchaseCA41007_4) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone41007_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .monthCA41008) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41009) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .stateLineCA41010) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .publicPhoneCA41012) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .telephoneSplit) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41016_5) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41019_5) rfl rfl]
  aligned := rfl
noncomputable def caLast40x2 : Chapter where
  required := Required.caLast40x2Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41020) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41021) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41022) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41023) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .serviceSurcharges) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .constitutionalCA41027) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone41028) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .fund91141030) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .fund91141031) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .notifyCA41032) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_41040) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .serviceSecurity) rfl rfl]
  aligned := rfl
noncomputable def caLast40x3 : Chapter where
  required := Required.caLast40x3Body
  programs := [
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .jointCA41045) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41046) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .pendingCA41049) rfl rfl]
  aligned := rfl
noncomputable def caLast40x7x1 : Chapter where
  required := Required.caLast40x7x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca41128) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .retainCA41129) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .auditCA41130) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .accessCA41131) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41132) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41133x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41133x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41133) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41133x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41133x4) rfl rfl]
  aligned := rfl
noncomputable def caLast40x7x2 : Chapter where
  required := Required.caLast40x7x2Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .fund91141135) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .trustCA41136_1) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .fund91141136) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .reimburseCA41137_1) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .fund91141137) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .fund91141138) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .firstFiscalCA41139) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .fund91141140) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .reimburseCA41141) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .noAppropriationCA41142) rfl rfl]
  aligned := rfl
noncomputable def caLast40x7x3 : Chapter where
  required := Required.caLast40x7x3Body
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_41143) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_41143_4) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_41143_8) rfl rfl]
  aligned := rfl
noncomputable def caLast40x7x4 : Chapter where
  required := Required.caLast40x7x4Body
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_41144) rfl rfl]
  aligned := rfl
noncomputable def caLast40x7x5 : Chapter where
  required := Required.caLast40x7x5Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41150) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41152) rfl rfl]
  aligned := rfl
noncomputable def caLast41 : Chapter where
  required := Required.caLast41Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone42100) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone42101) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .districtPhone42101_5) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .districtPhone42101_6) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone42101_7) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone42101_8) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone42101_9) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .districtPhone42102) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .districtPhone42102_5) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone42103_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .registerCA42103_2) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .districtPhone42103) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .districtPhone42104) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .districtPhone42105) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca42106) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_42107) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .annualCA42109) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca42110) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .sunsetCA42111) rfl rfl]
  aligned := rfl
noncomputable def caLast42x1 : Chapter where
  required := Required.caLast42x1Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43001) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .externalCA43002) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43002_3) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43003) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43004) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43005) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43006) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43007) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43008_1) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43008) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43009) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .agencyCA43010_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .agencyCA43010) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .directorCA43011_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .directorCA43011) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43012) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43013) rfl rfl]
  aligned := rfl
noncomputable def caLast42x2 : Chapter where
  required := Required.caLast42x2Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43053) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43054) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43056) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43057) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .registerCA43101) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca43102) rfl rfl]
  aligned := rfl
noncomputable def caLast42x6x1 : Chapter where
  required := Required.caLast42x6x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca43501) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43502) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca43503) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca43504) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43505) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca43506) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43507x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43507x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43507) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43507x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43507x4) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43507_5) rfl rfl]
  aligned := rfl
noncomputable def caLast42x7 : Chapter where
  required := Required.caLast42x7Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43551) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43552) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43553) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43554) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43555) rfl rfl]
  aligned := rfl
noncomputable def caLast42x8 : Chapter where
  required := Required.caLast42x8Body
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .omissionsCA43602) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43603) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43604) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .ordinaryCA43605) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .felonyCA43606) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43607) rfl rfl]
  aligned := rfl
noncomputable def caLast42x9 : Chapter where
  required := Required.caLast42x9Body
  programs := [
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca43651) rfl rfl]
  aligned := rfl
noncomputable def caLast43 : Chapter where
  required := Required.caLast43Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43800) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .definitionCA43801) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43802) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43803) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43804) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43805) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43806) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43807) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43808) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_43810) rfl rfl]
  aligned := rfl
noncomputable def caLast44 : Chapter where
  required := Required.caLast44Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_44000) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_44001) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .meaningCA44002) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_44003) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .registerCA44004) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_44005) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .insteadCA44006) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_44007) rfl rfl]
  aligned := rfl
noncomputable def caLast45x1 : Chapter where
  required := Required.caLast45x1Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45001) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .externalCA45002) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45003) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_45004) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45005) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45006) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45007) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_45008) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45009) rfl rfl]
  aligned := rfl
noncomputable def caLast45x2 : Chapter where
  required := Required.caLast45x2Body
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .solidCA45051) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .registerCA45101) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca45102) rfl rfl]
  aligned := rfl
noncomputable def caLast45x6x1 : Chapter where
  required := Required.caLast45x6x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca45851) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45852) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca45853) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca45854) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45855) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca45855x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45855x6x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45855x6x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45855x6) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45855x6x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45855x6x4) rfl rfl]
  aligned := rfl
noncomputable def caLast45x7 : Chapter where
  required := Required.caLast45x7Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts45901) rfl rfl]
  aligned := rfl
noncomputable def caLast45x8 : Chapter where
  required := Required.caLast45x8Body
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .omissionsCA45951) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45952) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_45953) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .ordinaryCA45954) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .felonyCA45955) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .prosecuteCA45956) rfl rfl]
  aligned := rfl
noncomputable def caLast45x9 : Chapter where
  required := Required.caLast45x9Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts45981) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .proprietaryCA45982) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45983) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_45984) rfl rfl]
  aligned := rfl
noncomputable def caLast46x1 : Chapter where
  required := Required.caLast46x1Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_46001) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees46001_5) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_46002) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_46003) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_46004) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .previousCA46005) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_46006) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .bargeCA46007) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .barrelsCA46008) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_46009) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .crudeCA46010) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees46011) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees46012) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .subjectCA46013) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .terminalCA46017) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .personsCA46020) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .productCA46021) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .pipelineCA46022) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .refineryCA46023) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees46024) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .shipmentCA46025) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .watersCA46027) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .tankerCA46028) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .vesselCA46029) rfl rfl]
  aligned := rfl
noncomputable def caLast46x2 : Chapter where
  required := Required.caLast46x2Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_46051) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_46052) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .debtCA46053) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees46054) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees46101) rfl rfl]
  aligned := rfl
noncomputable def caLast46x6x1 : Chapter where
  required := Required.caLast46x6x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca46601) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .recordsCA46602) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .powerCA46603) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca46604) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46605) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46606) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46607x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46607x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46607) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46607x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46607x4) rfl rfl]
  aligned := rfl
noncomputable def caLast46x7 : Chapter where
  required := Required.caLast46x7Body
  programs := [
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .treasurerCA46651) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .drawCA46652) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees46653) rfl rfl]
  aligned := rfl
noncomputable def caLast46x8 : Chapter where
  required := Required.caLast46x8Body
  programs := [
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .refusalCount) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .recordsSanctionCA46702) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_46703) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .generalCA46704) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .felonyCA46705) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_46706) rfl rfl]
  aligned := rfl
noncomputable def caLast46x9 : Chapter where
  required := Required.caLast46x9Body
  programs := [
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca46751) rfl rfl]
  aligned := rfl
noncomputable def caLast47 : Chapter where
  required := Required.caLast47Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47000) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47002) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47010) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_47015) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47020) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_47060) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47070) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47080) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47090) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47100) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .lithiumCommittee) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees47115) rfl rfl]
  aligned := rfl
noncomputable def caLast48x1 : Chapter where
  required := Required.caLast48x1Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_50101) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_50102) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_50103) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_50104) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .previousCA50105) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_50106) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_50107) rfl rfl]
  aligned := rfl
noncomputable def caLast48x2 : Chapter where
  required := Required.caLast48x2Body
  programs := [
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_50108_1) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca50108x2) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees50108) rfl rfl]
  aligned := rfl
noncomputable def caLast48x6x1 : Chapter where
  required := Required.caLast48x6x1Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_50152) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .auditCA50153) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca50154) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca50155) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca50155x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50155x6x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50155x6x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50155x6) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50155x6x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50155x6x4) rfl rfl]
  aligned := rfl
noncomputable def caLast48x7 : Chapter where
  required := Required.caLast48x7Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_50157) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .drawCA50158) rfl rfl]
  aligned := rfl
noncomputable def caLast48x8 : Chapter where
  required := Required.caLast48x8Body
  programs := [
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca50159) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .successorCA50160) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .unchangedCA50161) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca50162) rfl rfl]
  aligned := rfl
noncomputable def caLast49 : Chapter where
  required := Required.caLast49Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_53000) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts53001) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts53002) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_53003) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts53004) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts53005) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts53006) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_53007) rfl rfl]
  aligned := rfl
noncomputable def caLast50x1 : Chapter where
  required := Required.caLast50x1Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_55001) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .includedCA55002) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_55003) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_55004) rfl rfl]
  aligned := rfl
noncomputable def caLast50x2 : Chapter where
  required := Required.caLast50x2Body
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_55021) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca55022) rfl rfl]
  aligned := rfl
noncomputable def caLast50x6x1 : Chapter where
  required := Required.caLast50x6x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca55301) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_55302) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca55303) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca55304) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca55305) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55306x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55306x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55306) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55306x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55306x4) rfl rfl]
  aligned := rfl
noncomputable def caLast50x7 : Chapter where
  required := Required.caLast50x7Body
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .refusalCA55361) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_55362) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_55363) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts55363_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .residualCA55364) rfl rfl,
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .periodCA55365) rfl rfl]
  aligned := rfl
noncomputable def caLast50x8 : Chapter where
  required := Required.caLast50x8Body
  programs := [
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca55381) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep6 : Chapter where
  required := Required.caTaxNoticep6Body
  programs := [
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .monthlySupplierCA7651) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7652x5) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7652x7) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7652x8) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .floorReturnCA7653_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .floorReturnCA7653_2) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7653) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7655) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca7655x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca7656) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca7656x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca7657x1) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca7657) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7657x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca7658x1) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca7658) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7658x5) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x1) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x2) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x3) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x4) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x5) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x6) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x7) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x8) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7659x9) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca7659x91) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca7659x92) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca7659x93) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca7660) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca7661) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca7662) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca7663) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca7670) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7671) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca7672) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca7673) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca7674) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca7675x1) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7675) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7676) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7698) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7699) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7700) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7700x5) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7701) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7702) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7703) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7704) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7705) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7706) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7707) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7710) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7710x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7711) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7711x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7712) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7713) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca7714) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7715) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca7716) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7726) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7727) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_7728) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .actionCA7729) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_7730) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_7731) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_7732) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep7 : Chapter where
  required := Required.caTaxNoticep7Body
  programs := [
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_8751) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .vendorCreditCA8751_5) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8752) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .accompanyCA8753) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca8754) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca8754x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .alternativesCA8755) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca8760) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca8761) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca8762) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca8763) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8776) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8777) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8778) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8779) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8780) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca8781) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8782x1) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca8782) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca8783) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8801) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8802) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8803) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8804) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca8805) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca8826) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca8827) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca8828) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca8828x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca8829) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca8851) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca8851x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca8852) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca8852x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca8853) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca8854) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca8855) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca8876) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca8876x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca8877) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca8878) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca8878x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca8879) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca8880) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep14 : Chapter where
  required := Required.caTaxNoticep14Body
  programs := [
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .correctCA11426) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .objectionCA11427) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .recordCA11428) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .payMoreCA11429) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .privateCarsCA11430) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep30 : Chapter where
  required := Required.caTaxNoticep30Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca30181) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30182) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30183) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .accompanyCA30184) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca30185) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30185x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .electronicCA30186) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .consumerCA30187) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .electronicCA30188) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30190) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30191) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca30192) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30193) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30201) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30202) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30203) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30204) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30205) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca30206) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30207x1) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca30207) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca30208) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .taxAtOnceCA30210) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .distributorTax30211) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_30212) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_30213) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_30214) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_30215) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30221) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30222) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30223) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30224) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30225) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30241) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30242) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca30243) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca30243x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30244) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca30261) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca30261x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca30262) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca30263) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca30264) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30265) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca30266) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca30281) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca30281x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca30282) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca30283) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca30283x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca30284) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca30285) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep34 : Chapter where
  required := Required.caTaxNoticep34Body
  programs := [
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .liquorCA32251) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .alternativesCA32251_5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca32252) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca32252x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca32253) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca32253x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca32255) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca32256) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca32256x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca32257) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca32258) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32260) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca32261) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca32262) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca32263) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca32271) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32272x1) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca32272) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca32273) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca32291) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca32301) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca32301x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca32302) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca32303) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca32304) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca32305) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca32306) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32311) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca32312) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca32313) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep38 : Chapter where
  required := Required.caTaxNoticep38Body
  programs := [
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_38401) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .harvestCA38402) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .accompanyCA38403) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .alternativesCA38404) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca38405) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca38405x5) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38411) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38412) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38413) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38414) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38415) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca38416) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca38417) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca38418) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca38419) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38421) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38422) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38423) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38424) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca38425) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca38431) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca38432) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca38433) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca38434) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca38435) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca38441) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca38442) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca38443) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca38444) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca38445) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca38446) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca38447) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca38451) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca38451x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca38452) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca38453) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca38454) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca38454x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca38455) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep39 : Chapter where
  required := Required.caTaxNoticep39Body
  programs := [
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_40051) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .billCA40052) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_40053) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower40061) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .contentsCA40062) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .prescribeCA40063) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .accompanyCA40064) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca40065) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40065x5) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca40067) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40068) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca40069) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40069x5) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40071) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40072) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40073) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40074) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40075) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca40076) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca40077) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca40078) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca40079) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40081) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40082) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40083) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40084) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40085) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca40091) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca40092) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca40093) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca40094) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca40095) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca40096) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40097) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca40101) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca40101x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca40102) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca40103) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca40103x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca40104) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca40105) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep40 : Chapter where
  required := Required.caTaxNoticep40Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41050) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .supplierDeadlineCA41051) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .alternativesCA41052_1) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .phoneLines41052) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .prepaidPhone41053_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .accompanyCA41053) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca41054) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41054x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .payableCA41055) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .recordsCA41056) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca41060) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41061) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca41062) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41063) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41070) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41071) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41072) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41073) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41074) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca41075) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca41076) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41077) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca41078) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41080) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41081) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41082) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41083) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41084) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca41085) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca41086) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca41087) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca41088) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca41089) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca41090) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41091) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca41095) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca41095x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca41096) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca41097) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca41097x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca41098) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca41099) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep42 : Chapter where
  required := Required.caTaxNoticep42Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43152_13) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .leadCA43152_14) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43152) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43152_6) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43152x7) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43152_8) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts43152_9) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca43154) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca43154x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43155x01) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43155) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca43155x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca43157) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca43158) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca43158x5) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca43159x1) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca43159) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca43159x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .closingCA43160) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca43170) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca43171) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca43172) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca43173) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca43201x01) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca43201) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca43202) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43203) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca43204) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43301) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43302) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43303) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43304) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43305) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca43306) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca43307) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca43350) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca43351) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca43352) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep45 : Chapter where
  required := Required.caTaxNoticep45Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts45151) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca45152) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca45152x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca45153) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca45153x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca45155) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca45156) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca45156x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca45157) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca45158) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca45160) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca45161) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca45162) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca45163) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca45201) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca45202) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca45203) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca45301) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca45302) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca45303) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca45304) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca45305) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca45306) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca45307) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca45351) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca45352) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca45353) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep46 : Chapter where
  required := Required.caTaxNoticep46Body
  programs := [
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .resourceFees46151) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .alternativesCA46152) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca46153) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46153x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .oilReportCA46154_1) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca46154) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca46154x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca46156) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca46157) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca46157x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca46158) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca46159) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca46160) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46161) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca46162) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46163) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca46201) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca46202) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca46203) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46204) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca46205) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca46251) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca46252) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca46253) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca46254) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46255) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca46301) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca46302) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca46303) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca46351) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca46352) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca46353) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca46354) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca46355) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca46356) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca46357) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep48 : Chapter where
  required := Required.caTaxNoticep48Body
  programs := [
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .quarterlyCA50109) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .alternativesCA50110) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca50111) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca50111x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca50112x1) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca50112x10) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca50112x2) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca50112) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca50112x3) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca50112x4) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca50112x5) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca50112x6) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca50112x7) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca50112x8) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca50112x9) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca50113x1) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca50113x2) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca50113) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca50114) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca50115) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca50116) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca50117) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca50118) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca50119) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca50120x1) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca50120x2) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca50120) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca50120x3) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep50 : Chapter where
  required := Required.caTaxNoticep50Body
  programs := [
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .authenticateCA55040) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .alternativesCA55041_1) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca55041) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca55041x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca55042) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca55042x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca55044) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca55045x1) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca55045) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca55046) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca55046x5) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca55050) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca55051) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca55052) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca55053) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca55061) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca55062) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55063) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca55064) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca55081) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca55082) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca55083) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca55084) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca55085) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca55086) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca55087) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca55101) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca55102) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca55103) rfl rfl]
  aligned := rfl
noncomputable def caTaxNoticep51 : Chapter where
  required := Required.caTaxNoticep51Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60201x1) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_60201_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .monthlySupplierCA60201) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60201x3) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .floorReturnCA60201_4) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60202) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60204) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60204x5) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60204x6) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .busCA60205) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60205x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .trainOrHighwayCA60206) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca60207) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca60207x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca60208) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60208x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca60209) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca60210) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca60210x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca60211) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca60212) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca60250) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60251) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca60252) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60253) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60301) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60302) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60303) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60304) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60310) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca60311) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60312) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60313) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60314) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca60315) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60316) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca60317) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca60330) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca60331) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca60332) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60333) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60334) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60335) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60336) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60337) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60338) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60339) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60340) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca60350) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca60351) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca60352) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca60353) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca60354) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca60355) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60356) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .unlicensedDieselCA60360) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60361) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60361x5) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_60362) rfl rfl,
    install (Registered.SingleDecisionsRecordedSurchargesFrom46027.everyParagraph .actionCA60363) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_60364) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_60365) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_60366) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x1 : Chapter where
  required := Required.caFuelPart6x1Body
  programs := [
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7301) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_7302) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .aircraftCA7303) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .alcoholCA7304) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .approvedCA7305) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .aviationCA7306) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .blendedCA7307) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .blenderCA7308) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7309) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7310) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7311) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .entryQtyCA7312) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .finishedCA7313) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .tankCA7314) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .gallonCA7315) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .gasolineClassCA7316) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .componentCA7317) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .alcoholBlendCA7318) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .roadCA7319) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7320) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7321) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .industrialCA7322) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .licensedIndustrialCA7323) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7324) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .vehicleCA7325) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .coveredCA7326) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .poweredHighwayCA7327) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .poweredTrainCA7328) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .fuelPersonCA7329) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7330) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .operatorCA7331) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .positionCA7332) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .mechanismCA7333) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .operatorCA7334) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .refineryClassCA7335) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .removedCA7336) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7337) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7338) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .productionCA7339_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .terminalClassCA7339) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .operatorCA7340) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7341) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .railOperatorCA7342) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .vesselClassCA7343) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .vesselOperatorCA7344) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .taxPaidCA7345) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x10 : Chapter where
  required := Required.caFuelPart6x10Body
  programs := [
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .receiptsCA8301) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8302) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .inspectionCA8303) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .underOathCA8304) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x11 : Chapter where
  required := Required.caFuelPart6x11Body
  programs := [
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelReceipts8351) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelReceipts8352_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .transportCA8352_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .appropriationCA8352) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelReceipts8352_3) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelReceipts8352_4) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelReceipts8352_5) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelReceipts8352_6) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelReceipts8352_8) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .reportCostCA8352_9) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .monthlyCA8353) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .advanceCA8359) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .expensesCA8360) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x12 : Chapter where
  required := Required.caFuelPart6x12Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8401) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8402) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .licenseOffenseCA8403) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8404) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .motorAssessment) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_8406) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca8407) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x13 : Chapter where
  required := Required.caFuelPart6x13Body
  programs := [
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .definitionsCA8500) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8501) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .regionalRateCA8502) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8503) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8504) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .countyCA8505) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .contractCA8506) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8507) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .twoTransfersCA8508) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .expenseCA8509) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .sponsorCA8510) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .oversightCA8511) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .amendPlanCA8512) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8513) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8514) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .issuanceCA8515) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8516) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .interestCA8517) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .earlyRedemptionCA8518) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .paymentCA8519) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8520) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8521) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .deliveryCA8522) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .bondFundCA8523) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8524) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote8525) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .investmentCA8526) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x2 : Chapter where
  required := Required.caFuelPart6x2Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7360) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7361x1) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7361x2) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7361) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .atRackCA7362) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7363) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7364) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7365) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7366) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7367) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7368) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7369) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7370) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7371) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7372) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7373) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x3 : Chapter where
  required := Required.caFuelPart6x3Body
  programs := [
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .contextCA7385) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .aircraftCA7386) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .jetFuelCA7387) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .jetDealerCA7388) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7389) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .jetTankCA7390) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .jetUseCA7391) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7392) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7393) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7394) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .permitFirstCA7395) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .issueCA7396) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7397) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .toAeronauticsCA7398) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x4 : Chapter where
  required := Required.caFuelPart6x4Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7401) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7402) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .permitCA7403_1) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7403x2) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7403) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7404) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7405) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x5 : Chapter where
  required := Required.caFuelPart6x5Body
  programs := [
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7451) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7452) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .nontransferableCA7453) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .industryCA7460) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .carrierCA7470) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7486) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca7487) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7491) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7492) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .serviceCA7493) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .permitCauseCA7505) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7506) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .showCauseCA7507) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .opportunityCA7508) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .remainingStockCA7509) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .restorePermitCA7510) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .revokedCA7511) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .listAgentsCA7520) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart6x9x1 : Chapter where
  required := Required.caFuelPart6x9x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca8251) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .personnelCA8252) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .booksCA8253) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8254) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca8255) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca8256) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca8257) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8258x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8258x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8258) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8258x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8258x4) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart7x1 : Chapter where
  required := Required.caFuelPart7x1Body
  programs := [
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8601) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_8602) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .vehiclesCA8603) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8604) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8605) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .personCA8606) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .usesCA8607) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8608) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_8609) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8610) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .saleCA8611) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .tankCA8612) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .naturalCA8613) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .standardCA8615) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .interstateCA8619) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_8620) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_8621) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart7x10 : Chapter where
  required := Required.caFuelPart7x10Body
  programs := [
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .transferWithScheduleCA9301) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca9302) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .refundFirstCA9303) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_9304) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart7x11 : Chapter where
  required := Required.caFuelPart7x11Body
  programs := [
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .useOffenseCA9351) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .reportsCA9352) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .falseReturnCA9353) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .residualCA9354) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_9354_5) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_9355) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart7x2 : Chapter where
  required := Required.caFuelPart7x2Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8651) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8651x4) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8651x5) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8651x6) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8651x7) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8651x8) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8651x9) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8652) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .forestCA8653_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .offRoadCA8653) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8654) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8655) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8655x5) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8657) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart7x3 : Chapter where
  required := Required.caFuelPart7x3Body
  programs := [
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .interstateRuleCA8691) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart7x4 : Chapter where
  required := Required.caFuelPart7x4Body
  programs := [
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .permitCA8701) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8702) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .userIssuanceCA8703) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .revokeUserCA8704) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .unlawfulUserCA8705) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .impoundCA8706) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .restorePermitCA8707) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8708) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .permitCA8711) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8712) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .vendorIssuanceCA8713) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .vendorRevocationCA8714) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .vendorActsCA8715) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8716) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart7x5 : Chapter where
  required := Required.caFuelPart7x5Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8732x1) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8732) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .accountRecovery) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8733) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .receiptDutyCA8734) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .vendorProcedureCA8735) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart7x9x1 : Chapter where
  required := Required.caFuelPart7x9x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca9251) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca9252) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .receiptsCA9253) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .booksCA9254) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca9255x1) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca9255) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca9255x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .dmvInquiryCA9256) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca9257) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_9258) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9259x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9259x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9259) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9259x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9259x4) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart8 : Chapter where
  required := Required.caFuelPart8Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca9401) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .supersedeCA9405) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca9407) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .contractorCA9410) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .agreementCA9411) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca9420) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .refundLaterCA9425) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca9430) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .reserveCA9432) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .administrationCA9433) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart9 : Chapter where
  required := Required.caFuelPart9Body
  programs := [
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote9501) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote9502) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .valleyCA9502_5) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .transportVote9503) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_9504) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .countyTransfersCA9505) rfl rfl,
    install (Registered.SingleDecisionsRecordedFuelFrom7318.everyParagraph .ordinanceCA9506) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_9507) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x1 : Chapter where
  required := Required.caFuelPart51x1Body
  programs := [
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60001) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .productionCA60003_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .terminalClassCA60003) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .refineryClassCA60004) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .approvedCA60005) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .mechanismCA60006) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .removedCA60007) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .fuelPersonCA60008) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .operatorCA60009) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .positionCA60010) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .operatorCA60011) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .blenderCA60012) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60013) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60014) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60015) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .roadCA60016) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60017) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .tankCA60018) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .vehicleCA60019) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .entryQtyCA60021) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60022) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60023) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60024) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .gallonCA60025) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .poweredHighwayCA60026) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .highwayCA60027) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60029) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60030) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .dyedCA60031) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .undyedCA60032) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60033) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60034) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60035) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .ultimateSellerCA60036) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .ultimateBuyerCA60037) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60038) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60039) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60040) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .railOperatorCA60041) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .poweredTrainCA60042) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60043) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .retailerCA60044) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .operatorCA60047_1) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60047) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .taxPaidCA60048_1) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60048) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .vesselOperatorCA60049_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .vesselClassCA60049) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x10x1 : Chapter where
  required := Required.caFuelPart51x10x1Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca60601) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .personnelCA60602) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60603) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .receiptsCA60604) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60605) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .booksCA60606) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60607) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca60608) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60609) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60609x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60610) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60611x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60611x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60611) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60611x3) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60611x4) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x11 : Chapter where
  required := Required.caFuelPart51x11Body
  programs := [
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .transferWithScheduleCA60651) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelReceipts60652) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_60653) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .costsCA60654) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x12 : Chapter where
  required := Required.caFuelPart51x12Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60701) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60702) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .crossingCA60703) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .refundClaimCA60704) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60705) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .dieselSection6) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .generalCA60706) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .dieselSection7) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60707) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_60708) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca60709) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x2 : Chapter where
  required := Required.caFuelPart51x2Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60050x1) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60050x2) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60050) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .atRackCA60051) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60052) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60053) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60054) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60055) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60056) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60057) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60058) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60059) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60060) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60061) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_60062) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60063) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60064) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x3 : Chapter where
  required := Required.caFuelPart51x3Body
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60100) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60101) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60102) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_60103) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60105) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .permitCA60106_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .trainVendorCA60106) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60106_2) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60106x3) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60107) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .governmentCA60108) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x4 : Chapter where
  required := Required.caFuelPart51x4Body
  programs := [
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .contextCA60110) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60111) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_60112) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_60113) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .vendorCA60114) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60115) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60116) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .priorLicenseCA60120) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .nontransferableCA60121) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60122) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60128) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x5 : Chapter where
  required := Required.caFuelPart51x5Body
  programs := [
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .useIftaCA60130) rfl rfl]
  aligned := rfl
noncomputable def caFuelPart51x6 : Chapter where
  required := Required.caFuelPart51x6Body
  programs := [
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60131) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_60132) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .nontransferableCA60133) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .carrierCA60135) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60141) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60142) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .nontransferableCA60143) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .governmentPermitCA60146) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60151) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_60152) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .historyCA60153) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60161) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_60162) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .nontransferableCA60163) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60171) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60172) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .serviceCA60173) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .permitCauseCA60180) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60181) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .showCauseCA60182) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .opportunityCA60183) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .remainingStockCA60184) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .restorePermitCA60185) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .revokedCA60186) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .listAgentsCA60190) rfl rfl]
  aligned := rfl
noncomputable def caVLFEntire : Chapter where
  required := Required.caVLFEntireBody
  programs := [
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_10701) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_10702) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_10703) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_10704) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .registrationPeriodCA10705) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .distributionCA10706) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .subjectCA10751) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10752_1) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10752_2) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10752) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10752_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .nevadaCA10752_7) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10753_2) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10753) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10753_3) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10753_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .specialCA10753_5) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10753_6) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10753_7) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .irpCA10754_1) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue10754_11) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .prorationCA10755) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .restartCA10756) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10757) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10758) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10759) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10760) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_10766) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .appliesCA10767) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .exceptedCA10768) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .lateCA10769) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleCollect10770) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .tribalCA10781_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .ownershipCA10781) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10782) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10783_2A) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10783_2B) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10783A) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10783B) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10784) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10785) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .campusCA10786) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .airPatrolCA10787) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10788) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue10789) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleCollect10851) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .receiptCA10852) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .delinquentCA10853) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .dishonorCA10854_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .codePenaltyCA10854) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleCollect10856) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .repossessedCA10857) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleCollect10858) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .lienCA10876) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .remedyCA10877) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca10878) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleCollect10879) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .errorCA10901) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleCollect10902) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .agencyCA10951) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .staffCA10952) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11001) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11001_5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_11002) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .coachGeneralCA11003_1) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11003) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11004) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11004_5) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11005_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .cityExclusionCA11005_2) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11005) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11005_3) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11005_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .electionCA11005_5) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11005_6) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11006) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue11050) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue11051) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .vehicleDue11052) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .motorRevenue11053) rfl rfl]
  aligned := rfl
noncomputable def caRailcarsx1 : Chapter where
  required := Required.caRailcarsx1Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_11201) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_11202) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11203) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .personCA11204) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_11205) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .classCA11206) rfl rfl]
  aligned := rfl
noncomputable def caRailcarsx2 : Chapter where
  required := Required.caRailcarsx2Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_11251) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .inLieuCA11252) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca11253) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca11253x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca11254) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11271) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .reportTimeCA11272) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11273) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .valueCA11291) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11292) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_11293) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11294) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .estimateCA11311) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .serviceCA11312) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .redetermineCA11314) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .escapeCA11315) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11316) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11317) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .effectiveCA11318) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .interestPeriodCA11319) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .informCA11336) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_11337) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11338) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11339) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11340) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11341) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .closedPortionCA11342) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .immediateCA11351) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .emergencyNoticeCA11352) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .securityCA11353) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .lateCA11354) rfl rfl]
  aligned := rfl
noncomputable def caRailcarsx3 : Chapter where
  required := Required.caRailcarsx3Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_11401) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11403) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_11404) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_11405) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_11406) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11407) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca11408) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca11408x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca11409) rfl rfl]
  aligned := rfl
noncomputable def caRailcarsx7 : Chapter where
  required := Required.caRailcarsx7Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca11651) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_11651_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .booksCA11652) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .railRecordsCA11653) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .requestCA11654) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11655) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca11656) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca11657) rfl rfl]
  aligned := rfl
noncomputable def caRailcarsx8 : Chapter where
  required := Required.caRailcarsx8Body
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_11701) rfl rfl,
    install (Registered.SingleDecisionsRecordedTransportFrom11315.everyParagraph .refundCA11702) rfl rfl]
  aligned := rfl
noncomputable def caLocalVlf : Chapter where
  required := Required.caLocalVlfBody
  programs := [
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .countyCA11101) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_11102) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11103) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .operativeCA11104) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .repealCA11105) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11106) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .transferCA11107) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .residenceCA11108) rfl rfl]
  aligned := rfl
noncomputable def caLocalTransit : Chapter where
  required := Required.caLocalTransitBody
  programs := [
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11151) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11152) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11152_5) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .licenseRenewal) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11154) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .payCountyCA11155) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .countySitusCA11156) rfl rfl]
  aligned := rfl
noncomputable def caVehicleAssess : Chapter where
  required := Required.caVehicleAssessBody
  programs := [
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_11160) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11161) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11162) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11163_2) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11163) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11164) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11165) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11166) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .countyAssessment11167) rfl rfl]
  aligned := rfl
noncomputable def caRealTransfer : Chapter where
  required := Required.caRealTransferBody
  programs := [
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_11901) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .countyCA11902) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_11903) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .numberCA11911_1) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .reportedRealty11911) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .paysCA11912) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .mobileCA11913) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_11921) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .publicAcquisitionCA11922) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .reportedRealty11923) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .reportedRealty11924) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .reportedRealty11925) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_11926) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .reportedRealty11927) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .reconveyCA11928) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .financingCA11929) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .giftCA11930) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .reportedRealty11930_5) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .reportedRealty11931) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .recordFaceCA11932) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .recordingCA11933) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .refundCA11934) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .reportedRealty11935) rfl rfl]
  aligned := rfl
noncomputable def caCountyDefers : Chapter where
  required := Required.caCountyDefersBody
  programs := [
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_20800) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .contextCA20801) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20802_RTC20802_20113693) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20803_RTC20803_20113693) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20804_RTC20804_20113693) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_20805) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_20806) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .propertyTaxesCA20807) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20808_RTC20808_20113693) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .resolutionCA20810) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20811_RTC20811_20113693) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20812_RTC20812_20113693) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20813_RTC20813_20113693) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20814_RTC20814_20113693) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20815_RTC20815_20113693) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20816_RTC20816_20113693) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20817_RTC20817_20113693) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .feeCA20820) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20821_RTC20821_20113693) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .fundCA20822) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_20823_RTC20823_20113693) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .lateChargesCA20824) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .returnExcessCA20825) rfl rfl]
  aligned := rfl
noncomputable def caRemedyMotor : Chapter where
  required := Required.caRemedyMotorBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8260) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8261) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca8262) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8263) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca8264) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8265) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8266) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca8267) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca8268) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca8269) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca8270) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca8272) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca8273) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca8276) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca8277) rfl rfl]
  aligned := rfl
noncomputable def caRemedyUseFuel : Chapter where
  required := Required.caRemedyUseFuelBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9260) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9261) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca9262) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9263) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca9264) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9265) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9266) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca9267) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca9268) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca9269) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca9270) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca9271) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca9272x1) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca9272) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca9273) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca9274) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca9275) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca9276) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca9277) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca9278v202247425) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca9278v202247426) rfl rfl]
  aligned := rfl
noncomputable def caRemedyCT : Chapter where
  required := Required.caRemedyCTBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30458x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30458) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca30458x2) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30458x3) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca30458x4) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30458x5) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30458x6) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca30458x7) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca30458x8) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca30458x9) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca30459x1) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca30459x15v202247435) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca30459x15v202247436) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca30459) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca30459x2) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30459x2A) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca30459x3) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca30459x4) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30459x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca30459x6) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca30459x7) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .cigaretteReportCA30459_8) rfl rfl]
  aligned := rfl
noncomputable def caRemedyAlc : Chapter where
  required := Required.caRemedyAlcBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32460) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32461) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca32462) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32463) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca32464) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32465) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32466) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca32467) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca32468) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca32469) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca32470) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca32471) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca32471x5v202247438) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca32471x5v202247439) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca32472x1) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca32472) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca32473) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca32474) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca32475) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca32476) rfl rfl]
  aligned := rfl
noncomputable def caRemedyPower : Chapter where
  required := Required.caRemedyPowerBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca40200) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca40201) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca40202) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca40203) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca40204) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca40205) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca40206) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca40207) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower40208) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca40209) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca40210) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca40211) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca40211x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca40212) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40212x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca40213) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca40214) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca40215) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca40216) rfl rfl]
  aligned := rfl
noncomputable def caRemedyPhone : Chapter where
  required := Required.caRemedyPhoneBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41160) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41161) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca41162) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41163) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca41164) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41165) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41166) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca41167) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca41168) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca41169) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca41170) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca41171) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca41171x5v202247464) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca41171x5v202247465) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca41172) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41172x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca41173) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca41174) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca41175) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca41176) rfl rfl]
  aligned := rfl
noncomputable def caRemedyHazard : Chapter where
  required := Required.caRemedyHazardBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43511) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43512) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca43513) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43514) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca43515) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43516) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43517) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca43518) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca43519) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca43520) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca43521) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca43522) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca43522x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca43523) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca43523x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca43524) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca43525) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43526) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca43527) rfl rfl]
  aligned := rfl
noncomputable def caRemedyWaste : Chapter where
  required := Required.caRemedyWasteBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45856) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45857) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca45858) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45859) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca45860) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45861) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45862) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca45863) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca45864) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca45865) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca45866) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca45867) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca45867x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca45868) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca45868x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca45869) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca45870) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45871) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca45872) rfl rfl]
  aligned := rfl
noncomputable def caRemedyOil : Chapter where
  required := Required.caRemedyOilBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46611) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46612) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca46613) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46614) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca46615) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46616) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46617) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca46618) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca46619) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca46620) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca46621) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca46622) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca46623) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46623x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca46624) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca46625) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46626) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca46627) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca46628v202247488) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca46628v202247489) rfl rfl]
  aligned := rfl
noncomputable def caRemedyTank : Chapter where
  required := Required.caRemedyTankBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50156x1) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca50156x10) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca50156x11) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca50156x12) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca50156x13) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca50156x14) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50156x15) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca50156x16) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca50156x17) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca50156x18v202247497) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca50156x18v202247498) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50156) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca50156x2) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50156x3) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca50156x4) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50156x5) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50156x6) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca50156x7) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca50156x8) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca50156x9) rfl rfl]
  aligned := rfl
noncomputable def caRemedyFee : Chapter where
  required := Required.caRemedyFeeBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55321) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55322) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca55323) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55324) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca55325) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55326) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55327) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca55328) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca55329) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca55330) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca55331) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca55332) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca55332x5v2022474107) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca55332x5v2022474108) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca55333) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca55333x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca55334) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca55335) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55336) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca55337) rfl rfl]
  aligned := rfl
noncomputable def caRemedyDiesel : Chapter where
  required := Required.caRemedyDieselBody
  programs := [
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60621) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60622) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca60623) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60624) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca60625) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60626) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60627) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca60628) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca60629) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca60630) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca60631) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60632x1) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca60632) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca60633x1) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca60633) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca60633x2) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca60634) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca60635) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60636) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60637v2022474117) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca60637v2022474118) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep6 : Chapter where
  required := Required.caCollectExcisep6Body
  programs := [
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca7851) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca7852) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca7853) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca7854) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca7855) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca7861) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca7862) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca7863) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca7864) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca7865) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca7872) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca7881) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca7882) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca7883) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca7884) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca7891) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7892) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7893) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7894) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7895) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .securityDepositCA7916) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7931) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7932) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7933) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7934) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca7935) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .notifyCA7956) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .identifyCA7957) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .accelerateCA7958) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_7959) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca7982) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca7983) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep7 : Chapter where
  required := Required.caCollectExcisep7Body
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca8951) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8952) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8953) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8954) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8955) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca8956) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8957) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca8958) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca8971) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca8972) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca8973) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8991) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8992) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8993) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8994) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca8995) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca8996) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca9001) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca9002) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca9003) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca9011) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca9012) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca9012x5) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca9012x6) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca9013) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca9014) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_9021) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca9022) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_9023) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .enforceCA9024) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca9031) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca9032) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca9033) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca9033x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca9035) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca9036) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep14 : Chapter where
  required := Required.caCollectExcisep14Body
  programs := [
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11451) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11452) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca11453) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca11471) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca11472) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca11473) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca11474) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .serviceCA11475) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11491) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11492) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11493) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11494) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11495) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11496) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca11501) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca11502) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca11503) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca11511) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca11512) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca11513) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca11514) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_11521) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_11522) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_11523) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .enforceCA11524) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca11531) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca11532) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11533) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca11534) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep30 : Chapter where
  required := Required.caCollectExcisep30Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca30301) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca30302) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca30303) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca30311) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca30312) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca30313) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca30314) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca30315) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca30316) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30321) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30322) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca30341) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca30342) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca30343) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca30351) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca30352) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca30353) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30354) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca30354x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca30354x6) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca30354x7) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca30355) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca30356) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca30357) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca30358) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep34 : Chapter where
  required := Required.caCollectExcisep34Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca32351) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca32352) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca32361) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca32362) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca32363) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca32364) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca32365) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca32366) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca32367) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca32371) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca32372) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca32373) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca32374) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca32381) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca32382) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca32383) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca32384) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca32385) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca32386) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca32387x1) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca32387) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca32387x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca32388) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca32389) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca32389x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca32390) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep38 : Chapter where
  required := Required.caCollectExcisep38Body
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca38501) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca38502) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca38503) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca38503x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca38504) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca38504x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca38505) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38511) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38512) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38513) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38514) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_38515) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca38521) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca38522) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca38523) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca38524) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca38525) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca38531) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca38532) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca38541) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca38542) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca38543) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca38551) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca38552) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca38553) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca38554) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_38561) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_38562) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .clearanceCA38563) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .enforceCA38564) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca38565) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_38571) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38572) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38573) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .timberPower38574) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38575) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca38576) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca38577) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca38578) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep39 : Chapter where
  required := Required.caCollectExcisep39Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca40141) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca40142) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca40143) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca40144) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_40145) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca40151) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca40152) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca40153) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca40154) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca40155) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca40156) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca40157) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca40158) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca40161) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca40162) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca40163) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca40166) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40167) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca40167x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca40168) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca40169) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep40 : Chapter where
  required := Required.caCollectExcisep40Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca41115) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca41116) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca41117) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca41118) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_41119) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca41120) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca41121) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca41122) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca41123) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca41123x5) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca41123x6) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca41124x1) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca41124) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca41125) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca41126) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca41127) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca41127x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41127x6) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca41127x7) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca41127x8) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca41127x9) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep42 : Chapter where
  required := Required.caCollectExcisep42Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca43401) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca43402) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43413) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43414) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca43421) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca43422) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca43423) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca43431) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca43432) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca43433) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca43434) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca43441) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca43442) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca43443) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca43444) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca43444x2) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca43444x3) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca43445) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43446) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca43447) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca43448) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca43448x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca43449) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca43450) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep45 : Chapter where
  required := Required.caCollectExcisep45Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca45401) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca45402) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45451) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45452) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca45501) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca45502) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca45503) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca45551) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca45552) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca45553) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca45554) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca45601) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca45602) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca45603) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca45604) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca45605) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca45605x5) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca45606) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45607) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca45608) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca45609) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca45609x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca45610) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca45611) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep46 : Chapter where
  required := Required.caCollectExcisep46Body
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca46401) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca46402) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca46403) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca46404) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca46405) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca46406) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca46407) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca46411) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca46412) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46421) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46422) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca46431) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca46432) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca46433) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca46441) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca46442) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca46443) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca46444) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_46451) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca46452) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_46453) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .enforceCA46454) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca46461) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46462) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca46463) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46464) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca46464x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca46466) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca46467) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep48 : Chapter where
  required := Required.caCollectExcisep48Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca50121) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca50122) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50123) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50124) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca50125) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca50126) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca50127) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca50128) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca50129) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca50130) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca50131) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca50132) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca50133) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca50134) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca50135) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca50136) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca50136x5) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca50137) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50138) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca50138x5) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca50138x6) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca50138x7) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca50138x8) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca50138x9) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep50 : Chapter where
  required := Required.caCollectExcisep50Body
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca55121) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca55122) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55141) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55142) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca55161) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca55162) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca55163) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca55181) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca55182) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca55183) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca55184) rfl rfl,
    install (Registered.BusinessCreditsRetailTaxCompliance.everyParagraph .wasteAccounts55191) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca55201) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca55202) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca55203) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca55204) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca55205) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca55205x5) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca55206) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55207) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca55208) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca55209) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca55209x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca55211) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca55212) rfl rfl]
  aligned := rfl
noncomputable def caCollectExcisep51 : Chapter where
  required := Required.caCollectExcisep51Body
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca60401) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60402) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60403) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60404) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60405) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca60406) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60407) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca60408) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca60421) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca60422) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca60423) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60441) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60442) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60443) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60444) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca60445) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca60451) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca60452) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca60453) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60461) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca60462) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca60462x5) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca60462x6) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca60463) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca60464) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60471) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca60472) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_60473) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .enforceCA60474) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca60491) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca60492) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60493) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca60493x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca60495) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca60496) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep6 : Chapter where
  required := Required.caRefundExcisep6Body
  programs := [
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .agricultureCA8101_1) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelRefund8101) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noAircraftCA8101_5) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca8101x6) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .boatsCA8101_7) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelRefund8102) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .payCA8103) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .felonyCA8103_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .inspectCA8104) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .extendCA8104_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .threeYearsCA8105) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .insteadCA8106) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .lossCA8107) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8108) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelRefund8109) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca8126) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_8127) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca8127x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8128x1) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca8128) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca8129) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca8130) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8131) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noInjunctionCA8146) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca8147) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca8148) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8149) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_8149_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_8150) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca8151) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .assignmentCA8152) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8171) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8172) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8173) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca8174) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca8191) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep7 : Chapter where
  required := Required.caRefundExcisep7Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca9151) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca9151x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9152x1) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca9152) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9152x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca9152x3) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca9153) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca9155) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9156) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noInjunctionCA9171) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca9172) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca9173) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca9173x5) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_9173_6) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_9174) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .assignmentCA9175) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9181) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9182) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9183) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca9184) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca9196) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep14 : Chapter where
  required := Required.caRefundExcisep14Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca11551) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca11553) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca11553x5) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca11554) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca11555) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noInjunctionCA11571) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca11572) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca11573) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca11574) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_11574_5) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca11575) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_11576) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .assignmentCA11577) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca11596) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .railAssessment11597) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep30 : Chapter where
  required := Required.caRefundExcisep30Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30361) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30361x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30362x1) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30362) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30362x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .specificGroundsCA30363) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_30364) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca30365) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca30366) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30367) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30381) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30382) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30383) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca30384) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_30401) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca30402) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca30403) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_30404) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_30405) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_30406) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .assignmentCA30407) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca30421) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep34 : Chapter where
  required := Required.caRefundExcisep34Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca32401) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32402x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32402x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca32402) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca32402x3) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_32403) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca32404) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca32405) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32406) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .beerWine32407) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noInjunctionCA32411) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca32412) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca32413) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca32414) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_32415) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca32416) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca32417) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .assignmentCA32418) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32431) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32432) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32432x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca32433) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca32440) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep38 : Chapter where
  required := Required.caRefundExcisep38Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca38601) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca38602) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca38602x5) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca38603) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_38604) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca38605) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca38606) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca38607) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noInjunctionCA38611) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca38612) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca38613) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_38614) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca38615) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca38616) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_38617) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca38621) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38622) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca38623) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca38624) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca38631) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep39 : Chapter where
  required := Required.caRefundExcisep39Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca40111) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca40112x1) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca40112) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca40112x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca40112x3) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca40113) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_40114) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca40115) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca40116) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca40117) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca40121) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noInjunctionCA40125) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca40126) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca40127) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_40128) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca40129) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca40130) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_40131) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca40135) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca40136) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca40137) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep40 : Chapter where
  required := Required.caRefundExcisep40Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca41100) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41101x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41101x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca41101) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca41101x3) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca41102) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_41103) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca41104) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca41105) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41106) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca41107) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noInjunctionCA41108) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca41109) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca41110) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca41111) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca41112) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca41113) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41114x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41114x2) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca41114) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca41114x3) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep42 : Chapter where
  required := Required.caRefundExcisep42Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43451) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43451x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43452x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43452x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43452) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43452x3) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43453) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca43454) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca43455) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43456) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca43471) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca43472) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca43473) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca43474) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_43475) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca43476) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca43477) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca43478) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43481) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43482) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43483) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca43484) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca43491) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep45 : Chapter where
  required := Required.caRefundExcisep45Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45651) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45651x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45652x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45652x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45652) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45652x3) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_45653) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca45654) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca45655) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45656) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca45701) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca45702) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca45703) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca45704) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_45705) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca45706) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca45707) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca45708) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45751) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45752) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45753) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca45754) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca45801) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep46 : Chapter where
  required := Required.caRefundExcisep46Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46501) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46501x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46502x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46502x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46502) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46502x3) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .specificGroundsCA46503) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_46504) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca46505) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca46506) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46507) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca46521) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca46522) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca46523) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca46524) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_46525) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca46526) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca46527) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca46528) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46541) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46542) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46543) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca46544) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca46551) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep48 : Chapter where
  required := Required.caRefundExcisep48Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50139) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50139x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50140x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50140x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50140) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50140x3) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_50141) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca50142x1) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca50142) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50142x2) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca50143) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca50144) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca50145) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_50146) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_50147) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca50148x1) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_50148) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca50149) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50150x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50150) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50150x2) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca50150x5) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca50151) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep50 : Chapter where
  required := Required.caRefundExcisep50Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55221) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55221x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55222x1) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55222x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55222) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55222x3) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_55223) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca55224) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca55225) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55226) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca55242) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca55243) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca55244) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_55245) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca55246) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca55247) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca55248) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55261) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55262) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca55262x5) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_55263) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca55281) rfl rfl]
  aligned := rfl
noncomputable def caRefundExcisep51 : Chapter where
  required := Required.caRefundExcisep51Body
  programs := [
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelRefund60501) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .invoiceCA60502_1) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelRefund60502) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .taxBusCA60502_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .misuseCA60503_1) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelRefund60503) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca60503x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .dyeCA60504) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .payCA60505) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .authenticatedCA60505_5) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60506) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .threeYearsCA60507) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .insteadCA60508) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .insteadCA60508_3) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60511) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .fuelRefund60512) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca60521) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca60521x5) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60522x1) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca60522) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60522x2) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca60522x3) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca60523) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca60524) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60525) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .noInjunctionCA60541) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca60542) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca60543) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca60544) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_60545) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_60546) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca60547) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca60548) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60561) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60562) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60563) rfl rfl,
    install (Registered.StateProcedure.everyParagraph .ca60564) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca60581) rfl rfl]
  aligned := rfl
noncomputable def caPropertyCorrections : Chapter where
  required := Required.caPropertyCorrectionsBody
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4801) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4802) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4804) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4806) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .cannotEnjoinCA4807) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4808) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .disabledVeteranCA4831_1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4831) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .ownerClericalCA4831_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .smallClericalCA4832_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .controllerDeadlineCA4832) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4833x1) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4834) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .clericalDelinquentCA4834_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .consentNecessaryCA4835) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4836) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4836x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .dateAndChangeCA4837) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4837x5) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4838) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .erroneousAgainCA4839_1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4840) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_4841) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4842) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .stateClericalCA4876) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .stateAuditCA4876_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .hearIncreaseCA4877) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .boardRecordCA4878) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .notifyAuditorCA4879) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .preserveCA4880) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4911x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4911) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4912) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4913) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .demandHearing0CA4914) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4915) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4916) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4920) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4921) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4922) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .demandHearing1CA4923) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4924) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4925) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .unenforceableCA4946) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4947) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4948) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4985x05) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4985x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4985) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4985x2) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4985x3) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4985x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .cityTaxCA4986_2) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4986) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .publicForeclosureCA4986_3) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .recommendCA4986_4) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4986x5) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4986x6) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4986x8) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .needsComplianceCA4987) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_4988) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .againCA4990) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .quietLienCA4990_3) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4991) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4992) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5011) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .enterBoardCA5012) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .sendNoticeCA5013) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .countyRecordsCA5014) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .stateLandCA5026) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .deedUnaffectedCA5027) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .includedAtAuctionCA5028) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5029) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5061) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5062) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5063) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .continuesCA5064) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .lieuCA5071) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .commissionProofCA5072) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_5073) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5081) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5082x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5082) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .toPriceCA5083) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5084) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .noFiscalTaxCA5085) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_5086_1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5086) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5086x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .collectFromTransferorCA5087) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_5088) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .minorCA5089) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5090) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5091) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5096x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5096) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5096x3) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .retroactivityCA5096_5) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5096x7) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5096x8) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5097x02) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .notImpoundedCA5097_03) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5097x2) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5097) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .veteranCorrectionCA5097_3) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .mayIncludeCA5099) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .stateMoneyCA5100) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .fundSourceCA5101) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .moveToCountyCA5102) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .creditInsteadCA5103) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5104) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5105) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .chargesBaseCA5106) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .includeChargesCA5107) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .automaticVeteransCA5108) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca5109) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_5140) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5141) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5142) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .partOnlyCA5143) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .judgmentCA5144) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5145) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5145x5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5146) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5147) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5148) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .precedenceCA5149) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .lateBaseCA5149_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .courtInterestCA5150_5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5151) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .ancillaryFeesCA5152) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .impoundedInterestCA5153) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5161) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .evidenceCA5170) rfl rfl]
  aligned := rfl
noncomputable def caLevyLien : Chapter where
  required := Required.caLevyLienBody
  programs := [
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2151) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2152) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .rollOrderCA2152_5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2186) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .parcelSecurityCA2187) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .otherOwnerCA2188_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2188x10) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2188_11) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .sameLandCA2188) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2188x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .condoCA2188_3) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2188x4) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2188x5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2188x6) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2188x7) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2188x8) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2188x9) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .stateBilledCA2189_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2189) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2189x3) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2189x5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2189x6) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2189x7) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .clearanceCA2189_8) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .veteransBoardCA2190_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2190) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .interestItselfCA2190_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .noRecordCA2191_10) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2191x3) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2191x4) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2191_5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2191x6) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .statePriorityCA2192_1) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2192) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .officerProceedsCA2192_2) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2193) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2194) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2195) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2196) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .definitionsCA2201) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .adValoremCA2202) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_2203) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .classifiedCA2204) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .judicialCA2205) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .federalCostsCA2206) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .ballotCostsCA2206_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_2208) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_2208_5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2209) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .legislatedCA2210) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2211) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .livingCA2212) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .rateDefinitionCA2213) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .salesDefinitionCA2214) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .specialCA2215) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .deemedSpecialCA2216) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2227) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2228x1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2228) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2229) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2230) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .reviewBudgetCA2230_5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2232) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2233) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2235) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2237x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .reduceNextCA2237_4) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2237_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .articleAppliesCA2240) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2241) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .financeHearingCA2242) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .estimatedYearsCA2243) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .floorCA2244) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .detentionCA2246_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .outsideLimitCA2260) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .adjust135CA2260_5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2261x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .countyBaseCA2261) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .auditTransferCA2261_2) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2262) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .successorCA2262_2) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2263x1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2263) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .newDistrictCA2263_2) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2263x4) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2264) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .replaceByVoteCA2265) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2266x1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2266) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .timberDistributionCA2266_2) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2266x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .baseErrorCA2267) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .beyondCA2270) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2271x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .laborCA2271_15) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2271) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_2271_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .obligatoryPurposeCA2272) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2273x1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2273) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .publicLeaseCA2273_2) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2274) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .disasterNoteCA2275) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .incorrectRateDebtCA2276) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .rateElectionCA2277) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .organizationChargesCA2278) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .interest54902CA2279_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2280x01) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .municipalityCA2280_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2280) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2285) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2286) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2287x5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2288) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .combineVoteCA2289) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .organizationCA2295) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .boundaryCA2296) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .carryOverCA2297) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .exceedCA2298) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .impartialCA2299) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .functionalTestCA2305) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .articleEightCA2306) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2307) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2308) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .singleResetCA2309) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .rateErrorCA2325_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .localReportCA2325) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .missedFilingCA2326) rfl rfl]
  aligned := rfl
noncomputable def caAircraft : Chapter where
  required := Required.caAircraftBody
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5301) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_5302) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5303) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .exteriorCA5304) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_5331) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_5332) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_5362) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .guideValueCA5363) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .reviewCommercialCA5364) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .ownerStatementCA5365) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .airportOwnerCA5366) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5367) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .movementsCA5368) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5391) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5392) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5451) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5452) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5453) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .equalSchoolCA5454) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .educationCA5455) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5456) rfl rfl]
  aligned := rfl
noncomputable def caRacehorse : Chapter where
  required := Required.caRacehorseBody
  programs := [
    install (Registered.SingleDecisions.everyParagraph .uniformHorseCA5701) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_5702) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_5703) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .personCA5704) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_5705) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .yearDaysCA5706) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .priorYearCA5707) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .maleCA5710) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .broodCA5711) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .noFoalCA5712) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .stakesWinnerCA5713) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .stakesProducerCA5714) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .stakesYoungCA5715) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .youngYearCA5716) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .currentFoalCA5716_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_5717) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_5718) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .threeDaysCA5719) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5720) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5720_5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5720x6) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5721) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5722) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_5741) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5761) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5762) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5763) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .immediateCA5764) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5765) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .periodCA5766) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .filingPenaltyCA5767) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .businessBooksCA5768) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5781) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5782) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .transferTaxCA5783) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca5790) rfl rfl]
  aligned := rfl
noncomputable def caManufactured : Chapter where
  required := Required.caManufacturedBody
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5800) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5801) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5802) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5803) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .homeBasisCA5804) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5805) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .generalRulesCA5810) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5811) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5812) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5813) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5814) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .resaleCA5815) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5825) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5830) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5831) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5832) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5840) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .newTitlesCA5841) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .exchangeCA5842) rfl rfl]
  aligned := rfl
noncomputable def caAdvocate : Chapter where
  required := Required.caAdvocateBody
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5900) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5901) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5902) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5903) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5904) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5905) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5906) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .appraiserCA5907) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_5908) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5909) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .historicReportCA5910) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca5911) rfl rfl]
  aligned := rfl
noncomputable def caPayTax : Chapter where
  required := Required.caPayTaxBody
  programs := [
    install (Registered.SectionDecisions.everyParagraph .readCA_2501) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .coinsCA2502) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .eftCA2503_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .specialFundsCA2503) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2503x2) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_2504) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2505) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_2506) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .bankDepositCA2507) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .refundBankCA2508) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_2509_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2509) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2510) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2511x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .warrantOrderCA2511) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2512) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2513) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2514) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2515) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .notePenaltyCA2516) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2601) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .collectAllCA2602) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .initialChargeCA2603) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .subsequentChargeCA2604) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .ordinaryNovember) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .ordinaryFebruary) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .earlyDiscount) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .ordinarySequence) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .advanceDate) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2609) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .publicationCA2610) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .noticePeriod) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .thirdPartyBillCA2610_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .dischargeFilingCA2611_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2611) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2611x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .orderAmountCA2611_3) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_2611_4) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2611x5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2611x6) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2611x7) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .markDefaultCA2612) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2612x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .substituteCA2612_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .placeCA2613) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .entryOnRollCA2614) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .listsCA2614_5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2615) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .ineligibilityNoticeCA2615_5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2615x6) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2616) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .securedDecember) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .securedApril) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .shiftedDay) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .ordinaryCost) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2623) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .defaultDetailsCA2624) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2626) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2627) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .auditorReportCA2628) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .oathCA2629) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .creditAtFinalCA2630) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_2631) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .personalExposureCA2632) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .officeSuitCA2633) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .initialEvidenceCA2634) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_2635) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_2635_5) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .ordinaryPartial) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .securedLandCharge) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .countyElection) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .chosenNovember) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .chosenFebruary) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .chosenSequence) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .electedDecember) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .electedApril) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .electedDay) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .electedCost) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .delinquentRollCA2707) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .electedPartial) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .retentionBurdenCA2780) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .identityCA2780_5) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_2781) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2781x5) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_2782) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .wrongStubCA2783) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2801) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2802) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2811) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .remainderCA2812) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2821) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2823) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .auditPartCA2824) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2825) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2826) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_2827) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .eliminateCA2851) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2852) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .bookCA2853) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca2855) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .makeAvailableCA2856) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .securedOathCA2857) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .footSecuredCA2858) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_2859) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .delayedCA2860) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .noCreditCA2861) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .proofCA2862) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .dueCA2901) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .completeCA2902) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .mustCollectCA2903) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .ratesCA2905) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .transmitCA2909_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2910x1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2910x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .onRequestCA2910_7) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2913) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .transferAuthorityCA2921_5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2922) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2922x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .dischargeCA2923) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .formCA2927_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_2927) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .annualListCA2927_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .certifyCA2927_3) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .repairCA2927_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .proofCA2927_5) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_2927_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .partialReleaseCA2927_7) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .conclusiveCA2928_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .priorRollRetentionCA2928) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2951) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .inventoryCA2952) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .alternativeCA2953_1) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2953) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2954) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_2955) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .priorityCA2956) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .saleNoticeCA2957) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca2958) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .priorRedemptionCA2959) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .titleCA2960) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .excessCA2961) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .leftoverCA2962) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .outerDeadlineCA2963) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .movedCA3002) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .civilCollectionCA3003) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .suitEvidenceCA3004) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .serviceCostsCA3005) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca3006) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .suitPeriodCA3007) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca3101) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .amountCA3102) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_3103) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_3104) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .enforcementChargeCA3104_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .renewCA3105) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .executionCA3106) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca3107) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .postponedSaleCA3201) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .warrantEquivalentCA3202) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .advanceCA3203) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .feesToLienCA3204) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca3205) rfl rfl]
  aligned := rfl
noncomputable def caRedemption : Chapter where
  required := Required.caRedemptionBody
  programs := [
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .stillRedeemCA4101) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .additionalCA4101_5) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4102) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4103) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4104) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .chargeCollectorCA4104_3) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_4105_1) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_4105) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4105x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .receiptCA4106_1) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4106) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .retainCertificate) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4108) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4108x5) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4109) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4109x5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_4110) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4112) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .quietTitleCA4113) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4114) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4115) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_4116) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4131) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4132) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4141) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .removeCreditCA4142) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4143) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4151) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4153) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4154) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4155) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4156) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4157) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_4158) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .remainderRulesCA4159) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4186) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .backTaxCA4187) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4216) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4217) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4218) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .firstFifthCA4219) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4220) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4221) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_4222) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4222x5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_4223) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4225) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .usualCA4226) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .allPlansCA4336) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .restartingCA4337) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .abstractFormCA4372) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .postEachCA4373) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .certifyCA4374) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .correctCA4375) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .evidenceCA4376) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca4377) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .presumedSatisfiedCA4378) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .afterOmissionCA4379) rfl rfl]
  aligned := rfl
noncomputable def caDefaultSale : Chapter where
  required := Required.caDefaultSaleBody
  programs := [
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3351) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3352) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .postingsCA3353) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3361) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3362) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3363) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .fileAfterNotice) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3365) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3366) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3371) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3372) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3373) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .retainPosting) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3375) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3376) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3381) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3382) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .publicationContractCA3383) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .mayOrderCA3384) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3385) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3436) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .collectJune) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .incorrectCA3438) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .enterRollCA3439) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3441) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .giveListCA3442) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .notifyAssessorCA3443) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .alternativeCA3443_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .originalVoidCA3444) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .formPaymentCA3451) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3452) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .dishonorCA3455) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3456) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3691x1) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3691x2) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3691) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .descriptionByCA3691_3) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3691_4) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3691_5) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3691_6) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3692x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3692x2) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3692) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3692x3) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3692x4) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .creditSaleCA3693_1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3693v20224515) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3693v20224516) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .necessaryCA3694) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3695) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3695_3) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3695x4) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3695x5) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3698) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3698x5) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3698x7) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .removeParcelCA3698_8) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .lateResolutionCA3699) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .copyPublicationCA3700) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .stateCopyCA3700_5) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3701) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3702) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .publishDistrict) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3704) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3704_5) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3704x7) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .publicBidderCA3705) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3706x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3706) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3707) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .deliveredCA3708_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .executeCA3708) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .clericalCA3708_5) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3709) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3710) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .conclusiveCA3711) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3712) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .rankOfDeedsCA3713) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3716) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3718) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .trustCA3719) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3720) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .claimBasisCA3721) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3722) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .stayShareCA3723) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3724) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3725) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .defendCA3726) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .quietBuyerCA3727) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3728x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3728) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3729) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3731x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3731) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .agreementTaxCA3771) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .trusteeCA3772) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3772x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .equivalentCA3773) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3774) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .statePriceCA3775) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .noSaleCA3776) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .priorAgencyCA3791) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .otherPublicCA3791_3) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3791x4) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3791x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .jointCA3792) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3793x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3793) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .maxOptionCA3794) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3794x3) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .controllerCA3795) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3795x5) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3796) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3797) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .costJudge) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .publishAgreementCA3798) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca3799) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .costToAgencyCA3800) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3801) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_3802) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3803) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3804) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .fixRequiredCA3804_2) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3805) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3806) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .trustFundCA3808) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3809) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .crossProceedCA3810) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca3811) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .saleMarginCA3813) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .coagencyCA3841) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_3950) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .knownClaimantCA3951) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .unknownCA3952) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .unknownOrdinaryCA3953) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .specialLienNameCA3954) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .necessaryPartiesCA3955) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .pendenceCA3956) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .summonsContentsCA3957) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .postingCA3958) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .knownServiceCA3959) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .unknownServiceCA3960) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .rightsByPublicationCA3961) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_3962) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3963) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_3964) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .proceedsToTreasurerCA3965) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_3966) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_3967) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .bindingCA3968) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_3969) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_3970) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .treasurerCA3971) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyCollectionFrom2857.everyParagraph .specificCA3972) rfl rfl]
  aligned := rfl
noncomputable def caPropertyFunds : Chapter where
  required := Required.caPropertyFundsBody
  programs := [
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4651) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .statePortionCA4651_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .accountsCA4651_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .currentCA4653) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .federalLieuCA4653_2) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4653_4) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4653_6) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4653x7) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .delinquentListCostCA4653_8) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .currentMovableCA4655) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4655_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .movablePenaltyCA4655_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .priorAssessmentCA4656_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .priorTaxCA4656) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4656_2) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4656_3) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4656x4) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_4656_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .holdPlanCA4656_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .distributionOnTerminationCA4656_7) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .delinquentMovableCA4658) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4658_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .lateMovablePenaltyCA4658_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .trustTaxCA4671) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .trustAssessmentCA4671_3) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4672x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .notifyCostCA4672_2) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4672) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4672x3) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4673x1) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4673) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .releasedCA4674) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4675x1) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4675) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4676) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4701) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4702) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4702x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .stopAgencyCA4702_7) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4703) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4703x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .orangeReserveCA4703_3) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .stillExtendCA4704) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4705) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .firstSecondCA4706) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4707) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4708) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4709) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4710) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4711) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4713) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .advanceAssessmentCA4713_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .limitsOnWithdrawalCA4714) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .depositoryCA4715) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .floorMandatoryCA4716) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4717) rfl rfl]
  aligned := rfl
noncomputable def caSaleCertificates : Chapter where
  required := Required.caSaleCertificatesBody
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4501) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .penaltyAssignedCA4502) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .dateAttachedCA4503) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .remainsCA4504) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4505) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4511) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .earmarkCA4512) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .owedLimitCA4513) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .eligibleCA4521) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .collectionsEntryCA4522) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4523) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4524) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .endCollectionCA4525) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_4526) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4527) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4528) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .listCertificateCA4529) rfl rfl,
    install (Registered.SingleDecisionsRecordedTaxSaleFrom4337.everyParagraph .transferCA4530) rfl rfl,
    install (Registered.StateProcedureDelinquentParcelBidding.everyParagraph .ca4531) rfl rfl]
  aligned := rfl
noncomputable def caOpenAcres : Chapter where
  required := Required.caOpenAcresBody
  programs := [
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca421) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca421x5) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca422) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .agEasementCA422_5) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca422x7) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca423) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca423x3) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_423_4) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca423x5) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca423x7) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca423x8) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .mustUse435CA423_9) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .mayModifyCA424) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca426) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .mayIncludeMineralsCA427) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .noResidenceCA428) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .bearingCropsCA429) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .bestAgUseCA430) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .priorSubmissionCA430_5) rfl rfl]
  aligned := rfl
noncomputable def caTPZ : Chapter where
  required := Required.caTPZBody
  programs := [
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca431) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_432) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .designationCA433) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca434x1) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .provisionalGradingCA434) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .advisoryCA434_2) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca434x5) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca435) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .exemptTreesCA436) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca437) rfl rfl]
  aligned := rfl
noncomputable def caMills : Chapter where
  required := Required.caMillsBody
  programs := [
    install (Registered.SingleDecisions.everyParagraph .qualifiesCA439_1) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .restrictionCA439) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca439x2) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca439x3) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .historicRecordCA439_4) rfl rfl]
  aligned := rfl
noncomputable def caLocalValue : Chapter where
  required := Required.caLocalValueBody
  programs := [
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca401x10) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .preserveSettlementCA401_12) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_401_13) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca401x15) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca401x16) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca401x17) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_401) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca401x20) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_401_3) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca401x4) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .boardDataCA401_5) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca401x6) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca401x8) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca402x1) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .cultivationCA402) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .mustRecordCA402_2) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .healthLimitsCA402_3) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_402_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_402_9) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_402_95) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .landPatentCA403) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .locationCA404) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca405) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .periodicCA405_5) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .statisticsCA407) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca408x1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca408x2) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca408) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca408x3) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca408x4) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca409) rfl rfl]
  aligned := rfl
noncomputable def caAssetsByPlace : Chapter where
  required := Required.caAssetsByPlaceBody
  programs := [
    install (Registered.SingleDecisions.everyParagraph .carrierCA1016) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_1017) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_1018) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_1019) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_1020) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .contentCA1021) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .transitPenaltyCA1022) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .crossingCA1136) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_1137) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .outsideDocumentationCA1138) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_1139) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_1140) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_1141) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .faaCA1150) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_1151) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1152v20193332) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1152v20193333) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1153x5) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1154) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1155) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .federalLimitCA1156) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1157) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1160) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1161) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1162) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .missingHeirCA982_1) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_982) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .litigatedCA983) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .tollRoadCA984) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_985) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .artistCA986) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .localOutsideCA987) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca988) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .noPawnbrokerCA989) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .migratoryCA990) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca994) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca995) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca995x2) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca996) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca997) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca998) rfl rfl]
  aligned := rfl
noncomputable def caStateAssets : Chapter where
  required := Required.caStateAssetsBody
  programs := [
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .annualCA721) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca721x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .stateValueCA722) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca722x5) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_723_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .unitElectionCA723) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .businessDayCA724) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .phoneCA725) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_731) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_732) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca733) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .requiredPetitionCA741) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .leadCA742) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .deliberationsCA743) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca744) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_745) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_746) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_747) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .allocationHearingCA748) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .decisionCA749) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca755) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca756) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .correctAfterRollCA758) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca759) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca760) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca826) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .specificAnswerCA827) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .makeAvailableCA828) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_829) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca830x1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca830) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .demandFromAssessorCA831) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .assistanceCA832) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca833) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .retentionCA834) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .escapedLienCA861) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_862) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca863) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca864) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .misallocationCA865) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_866) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca867) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .consentCA868) rfl rfl]
  aligned := rfl
noncomputable def caEqualize : Chapter where
  required := Required.caEqualizeBody
  programs := [
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1601) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .inspectionCA1602) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1603) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1603x5) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1604) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1605) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .privateSegmentCA1605_4) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1605x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .notifyApplicantCA1605_6) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1606) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .beforeReductionCA1607) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .examWaiverCA1608) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .evidenceCA1609) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1609x4) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .witnessCounty) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .protectedMaterialCA1609_6) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_1609_8) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .presenceCA1610_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .knownFalseCA1610_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .noUniformChangeCA1610_6) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1610x8) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .recordingCA1611) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1611x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .feeWithoutLimit800CA1611_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .paidConflictCA1612_5) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1612x7) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1614) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .governmentReviewCA1615) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1616) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .countyCreatesCA1620) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .boardsCA1621) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1622x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .originalDrawCA1622) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1622x2) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .alternates) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1622x6) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .appointCA1623_1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1623) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1624x01) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1624x02) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1624x05) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1624x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .recuseCA1624_2) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1624) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .challengeMember) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .removalCA1625) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .increaseBoardsCA1626_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .endBoardsCA1626) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .clerkCA1628) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1630) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .localOfficerCA1636) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1637) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .legalCounselCA1638) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .recommendCA1639) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1640x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .informBindingCA1640) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1641x1) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_1641) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .extendedCA1641_2) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1641x5) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1642) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1643) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .transmitPanelCA1644) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1645) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .oneUnitCA1645_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .applyChangesCA1646_1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1646) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .verifiedCA1647) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .showBoardCA1648) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .sendCA1649) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .auditorPenaltyCA1650) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .unsecuredRollCA1651) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_1716) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1717x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .technicalCA1717) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .authorityCA1718) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .countyChargeCA1719) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .noDelegationCA1720) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .soleRoutesCA1721) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1750) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .countiesAppeal) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_1752_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .uniformRulesCA1752_2) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1752) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .defaultArticlesCA1752_3) rfl rfl,
    install (Registered.StateProcedureJudicialParcelRefunds.everyParagraph .ca1752x4) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1753x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .supervisorExclusionCA1753_2) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_1753) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .superiorWhereCA1753_3) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1754) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1755x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .accessionCA1755) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_1756) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_1815) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .mirrorMethodsCA1816) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1817) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1840) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .correctNowCA1841) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_2050) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .fullRollCA2051) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_2052) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_2053) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_2055) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .publicPropertyCA2056) rfl rfl,
    install (Registered.SingleDecisionsRecordedEqualization.everyParagraph .excludeWaterRightsCA2125) rfl rfl]
  aligned := rfl
noncomputable def caDistrictShare : Chapter where
  required := Required.caDistrictShareBody
  programs := [
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca2131) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca2132) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca2133) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_2134) rfl rfl]
  aligned := rfl
noncomputable def caLandExemptions : Chapter where
  required := Required.caLandExemptionsBody
  programs := [
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset201_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .presumptionCA201) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset201_2) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset201_3) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset201_4) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset201_5) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset201_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .parksCA201_7) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset202_2) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset202) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset202_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .pupilsCA202_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .ucPersonalCA202_7) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .attributionCA203_1) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .civicAsset203) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_203_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .cemeteryScopeCA204) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_205_1) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .residenceBill205) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .residenceBill205_5_1) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .residenceBill205_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .identifyMilitaryCA205_6) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .communityUse206_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .churchScopeCA206) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .worshipLeaseTwelfthsCA206_2) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .communityUse207_1) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .communityUse207) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_208) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .vesselCA209) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .duringConstructionCA209_5) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll211) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase212) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll213) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .communityUse213_5) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .communityUse213_7) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_01) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_02) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_03) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_05) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_06A) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_06B) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_07) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_08) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_09) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .sitesCA214_1) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_214_10) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .hospitalNeedsCA214_11) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .redevelopFourthsCA214_13) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_14) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_15_1) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_15) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_16) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_17) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_18) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .affordableSite214_19) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_2) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .rentalWelfare214A) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .rentalWelfare214B) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_214_3) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .belowCollegeCA214_4) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_5) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .physiciansCA214_7) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_8) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .exemptUse214_9) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .communityUse215_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .veteransCA215) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .protectedBingoCA215_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .programmingCA215_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .blindStandCA216) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll217_1) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll217) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .residenceBill218_2) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .residenceBill218) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .residenceBill218_3) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .residenceBill218_4) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_218_5) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .residenceBill218_6) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_219) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .serviceOnlyCA220) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll220_5) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .communityUse221) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .zooCA222) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .groundsCA222_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_223) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll224) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll225) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .communityUse225_5) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll226) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll227) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll228) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .goodsRoll229) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_230_RTC230_20006012) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_231_RTC231_200347112) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_232_RTC232_19741405) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .seedCA234) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_235) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_236_RTC236_198812961) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_236_5_RTC236_5_20016091) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .housingClaim237) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_241_RTC241_20011611) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_242_RTC242_202480119) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_251_RTC251_198812714) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_252_1) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_252_RTC252_1969143) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .otherOathCA253) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_253_5_RTC253_5_19741107) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_254_2) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_254) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_254_5_RTC254_5_20183756) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_254_6_RTC254_6_20183757) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_255_1_RTC255_1_1971147) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_255_RTC255_19979413) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_255_2_RTC255_2_19916464) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_255_3) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_255_6) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_255_7) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .translationCA255_8) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_256_RTC256_1976681) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_256_5_RTC256_5_1966147) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_256_6_RTC256_6_20036044) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_256_7_RTC256_7_20036045) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_257_1_RTC257_1_19833123) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_257_RTC257_20022143) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_258_RTC258_1963244) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_259_10_RTC259_10_1974186) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_259_11) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .housingClaim259_13) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .housingClaim259_14) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .housingClaim259_15) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_259) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_259_5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_259_7) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_259_8) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_259_9) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .waivedCA260) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_261_RTC261_198467816) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_270_RTC270_200277517) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_271_RTC271_2025723) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_271_5_RTC271_5_2025724) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_272_RTC272_200347112_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .overseasCA273) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_273_5_RTC273_5_19979416) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_275_RTC275_19979417) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_275_5) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_276_1_RTC276_1_20101501) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_276_2_RTC276_2_20113519) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_276_RTC276_2010328211) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_276_3_RTC276_3_200277524) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_276_5) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_277_RTC277_20214301) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .sendReminderCA278) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_279_RTC279_20112022) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_279_5_RTC279_5_198041110) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_280) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_281) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_282_RTC282_1967148) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_282_5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_283) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_284) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_285_RTC285_199549912) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_286) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_287_RTC287_20255494) rfl rfl]
  aligned := rfl
noncomputable def caLandMap : Chapter where
  required := Required.caLandMapBody
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_321) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .byfederalCA322) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .bygrantCA323) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .bycityCA324) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .byofficialCA325) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .byunofficialCA326) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .digitalCA327_1) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_327_RTC327_2023131204) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .subdivideCA327_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .byotherCA328) rfl rfl]
  aligned := rfl
noncomputable def caLandTools : Chapter where
  required := Required.caLandToolsBody
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_410) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca411) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .localAgencyCA412) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_413) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_414) rfl rfl]
  aligned := rfl
noncomputable def caLandPropertyReturns : Chapter where
  required := Required.caLandPropertyReturnsBody
  programs := [
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca441) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca441x5) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca442) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .duplicateCA443_1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca443) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .costCA445) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_448) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .protectedInfoCA451) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca452) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .countyOathCA453) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca454) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .cannotCombineCA455) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_456) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .mustCiteCA457) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .parcelLimitCA458) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .surveyLienCA459) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_459_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .estimateAbsentCA460) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .falseStatementCA461) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca462) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca463) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_464) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca465) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca467) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .courtOrderAvailableCA468) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca469) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca470) rfl rfl]
  aligned := rfl
noncomputable def caLandPenaltyProperty : Chapter where
  required := Required.caLandPenaltyPropertyBody
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_501) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .wrongfullyLowCA502) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_503) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_504) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_505) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_506) rfl rfl]
  aligned := rfl
noncomputable def caLandEscaped : Chapter where
  required := Required.caLandEscapedBody
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_531_1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca531) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca531x2) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_531_3) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_531_4) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_531_5) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca531x6) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca531x7) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca531x8) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .lowAssessmentCA531_9) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca532x1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca532x2) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca532) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .escapeBalance) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca534) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_535) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca536) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca538) rfl rfl]
  aligned := rfl
noncomputable def caLandInventoryAssessment : Chapter where
  required := Required.caLandInventoryAssessmentBody
  programs := [
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_1251) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .fallbackCA1252) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .generalFundCA1253) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1254) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .privateLandCA1255) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_1256) rfl rfl]
  aligned := rfl
noncomputable def caLandOfficerBonds : Chapter where
  required := Required.caLandOfficerBondsBody
  programs := [
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .officerBondCA1361) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .taxpayerAffidavitCA1362) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_1363) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_1364) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca1365) rfl rfl,
    install (Registered.SingleDecisionsRecordedPropertyRelief.everyParagraph .forfeitCA1366) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_1367) rfl rfl]
  aligned := rfl
noncomputable def caElectronicSales : Chapter where
  required := Required.caElectronicSalesBody
  programs := [
    install (Registered.SingleDecisionsRecordedStamped.everyParagraph .hopeTitleCA31000) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .vaporSale31001) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .vaporSale31002) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_31003) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .vaporSale31004) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .vaporSale31005) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .vaporSale31008) rfl rfl]
  aligned := rfl
noncomputable def caQuarteredLevy : Chapter where
  required := Required.caQuarteredLevyBody
  programs := [
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise36001) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise36005) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_36006) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_36011) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise36021) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise36031) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_36032) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_36033) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise36034) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_36035) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .continuingCA36036) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_36037) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise36038) rfl rfl,
    install (Registered.BusinessCreditsAnnualVehicleLicenses.everyParagraph .businessExcise36039) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .fundNetCA36041) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_36042) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .invalidityCA36043) rfl rfl]
  aligned := rfl
noncomputable def caDisclosureRecords : Chapter where
  required := Required.caDisclosureRecordsBody
  programs := [
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19542x1) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_19542) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_19542_3) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19543) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_19544) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19545) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .committeeCA19546) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_19546_5) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19547) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19547x5) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19548) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19548x2) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19548x3) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .juriesCA19548_4) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19548x5) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19548x8) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19548x9) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19549) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19550) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19551x1) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19551x2) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19551) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19551x3) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19551x4) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19551x5) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19551x6) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_19552) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19553) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19554x1) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19554x2) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19554) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19555) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19556) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19557) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19558) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19560) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_19560_5) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19561) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .governmentCostsCA19562) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .statisticsCA19563) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19564) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19565) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .otherCollectionsCA19566) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_19567) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .individualRecordsCA19570) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca19571) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca19572) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[84]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def caVoluntaryGifts : Chapter where
  required := Required.caVoluntaryGiftsBody
  programs := [
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection449) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount449) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram449) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires449) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection448) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount448) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram448) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires448) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection438) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount438) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram438) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires438) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection403) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount403) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18743) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires403) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection424) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount424) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram424) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires424) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount439) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram439) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection439) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires439) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18761) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18762) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection401) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount401) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram401) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires401) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection400) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount400) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18773) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18791) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18792) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection405) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount405) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram405) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires405) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection406) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount406) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram406) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires406) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection408) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount408) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram408) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires408) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection407) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount407) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram407) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18854) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires407) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount445) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram445) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection445) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires445) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection413) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount413) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram413) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires413) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18871) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18872) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18873) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18874) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .fund18881) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection447) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount447) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram447) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires447) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection422) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount422) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram422) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires422) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection423) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount423) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram423) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires423) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateAccount431) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateProgram431) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateElection431) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .stateExpires431) rfl rfl]
  aligned := rfl
noncomputable def caConstruction : Chapter where
  required := Required.caConstructionBody
  programs := [
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax70) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax70z5) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_71) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax72) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax73) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax74) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax74z3) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax74z5) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax74z6) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax74z7) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax74z8) rfl rfl]
  aligned := rfl
noncomputable def caPenal : Chapter where
  required := Required.caPenalBody
  programs := [
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19701) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19701x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .concessionCA19702) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .omittedReturnCA19703) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .limitationCACA19704) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19705) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_19706) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19707) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_19708) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_19709) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_19710) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_19711) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19712) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19713) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_19714) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19715) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca19717) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19718) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19719) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19720) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19721) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca19722) rfl rfl]
  aligned := rfl
noncomputable def caAdministration : Chapter where
  required := Required.caAdministrationBody
  programs := [
    install (Registered.everyHouseholdParagraph .coveredParts) rfl rfl,
    install (Registered.everyHouseholdParagraph .incomeWords) rfl rfl,
    install (Registered.everyHouseholdParagraph .sameDocuments) rfl rfl,
    install (Registered.everyHouseholdParagraph .cureWatersEdge) rfl rfl,
    install (Registered.everyHouseholdParagraph .newProgram) rfl rfl,
    install (Registered.everyHouseholdParagraph .employeeRule) rfl rfl,
    install (Registered.everyHouseholdParagraph .taxpayerReport) rfl rfl,
    install (Registered.everyHouseholdParagraph .withholdingIdentity) rfl rfl,
    install (Registered.everyHouseholdParagraph .machineReturn) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec18410_2) rfl rfl,
    install (Registered.everyHouseholdParagraph .holiday7503) rfl rfl,
    install (Registered.everyHouseholdParagraph .continuation93) rfl rfl,
    install (Registered.everyHouseholdParagraph .accruedRights) rfl rfl,
    install (Registered.everyHouseholdParagraph .priorIncomeRule) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax18415) rfl rfl,
    install (Registered.everyHouseholdParagraph .lastAddress) rfl rfl,
    install (Registered.everyHouseholdParagraph .secureFolder) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax18417) rfl rfl]
  aligned := rfl
noncomputable def caBoardAdmin : Chapter where
  required := Required.caBoardAdminBody
  programs := [
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .partsCA19501) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .officesCA19502) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19503) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19504) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19504x5) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19504x7) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .boardStaffCA19505) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19506) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .temporaryCA19507) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .travelExpensesCA19508) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .faithfulStaffCA19509) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .staffOathCA19511) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_19512) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_19516) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19517) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19518) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .claimsToEDDCA19519) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19520) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca19521) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19522) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19523) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19523x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .boardRewardCA19525) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19526) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19528) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19529) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .retentionCA19530) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19532) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19533) rfl rfl]
  aligned := rfl
noncomputable def caTaxForms : Chapter where
  required := Required.caTaxFormsBody
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19581) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19582) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19582x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .marriedLineCA19583) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .mailedFormsCA19584) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19585) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19586) rfl rfl]
  aligned := rfl
noncomputable def caSpecialFees : Chapter where
  required := Required.caSpecialFeesBody
  programs := [
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19590) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19591) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .reimburseCA19592) rfl rfl]
  aligned := rfl
noncomputable def caIncomeFunds : Chapter where
  required := Required.caIncomeFundsBody
  programs := [
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .transmitCA19601) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19602) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19602x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .warrantsCA19603) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19604) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19605) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19607) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19611) rfl rfl]
  aligned := rfl
noncomputable def caSpecialTransactions : Chapter where
  required := Required.caSpecialTransactionsBody
  programs := [
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19751) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19752) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19753) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19754) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19755) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19761) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19762) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19763) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19764) rfl rfl,
    install (Registered.everyHouseholdParagraph .missingFTB) rfl rfl,
    install (Registered.everyHouseholdParagraph .lacksSubstance) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19777) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19777x5) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_19778) rfl rfl]
  aligned := rfl
noncomputable def caCaseYears : Chapter where
  required := Required.caCaseYearsBody
  programs := [
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .independentCA19801) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19802) rfl rfl]
  aligned := rfl
noncomputable def caRefundRights : Chapter where
  required := Required.caRefundRightsBody
  programs := [
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19301) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19302) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19303) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19304) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19306) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19307) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19308) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19309) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[123]'(by decide +kernel))) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19311x5) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19312) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19313) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19314) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19316) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19321) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca19322x1) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca19322) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19323) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19324) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19325) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19331) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19332) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19333) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19334) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19335) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19340) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19341) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19342) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19343) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19344) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19345) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19346) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19347) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19348) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19349) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19350) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19351) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19354) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19355) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19361) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19362) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19363) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19364) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19365) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19368) rfl rfl]
  aligned := rfl
noncomputable def caCollectionSuits : Chapter where
  required := Required.caCollectionSuitsBody
  programs := [
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19371) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19372) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19373) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19374) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19375) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19376) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19377) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19377x5) rfl rfl]
  aligned := rfl
noncomputable def caRefundActions : Chapter where
  required := Required.caRefundActionsBody
  programs := [
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19381) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19382) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19383) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19384) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19385) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19387) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19388) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19389) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19390) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19391) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19392) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19393) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19394) rfl rfl]
  aligned := rfl
noncomputable def caCancelTaxes : Chapter where
  required := Required.caCancelTaxesBody
  programs := [
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19431) rfl rfl]
  aligned := rfl
noncomputable def caEarnings : Chapter where
  required := Required.caEarningsBody
  programs := [
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19850) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19851) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19852) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19853v20232771) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19853v20232772) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19854) rfl rfl]
  aligned := rfl
noncomputable def caAgreements : Chapter where
  required := Required.caAgreementsBody
  programs := [
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_22000_RTC22000_20262329) rfl rfl]
  aligned := rfl
noncomputable def caProtests : Chapter where
  required := Required.caProtestsBody
  programs := [
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19031) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19032) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19033) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19034) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19035) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19036) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19041) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19041x5) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19042) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19043) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19043x5) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19044) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19045) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19046) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19047) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19048) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19049) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19050) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19051) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19052) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19054) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19057) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19058) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[121]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[122]'(by decide +kernel))) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19061) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19063) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19064) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19065) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19066) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19066x5) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19067) rfl rfl]
  aligned := rfl
noncomputable def caDerivative : Chapter where
  required := Required.caDerivativeBody
  programs := [
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19071) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19072) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19073) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19074) rfl rfl]
  aligned := rfl
noncomputable def caUrgent : Chapter where
  required := Required.caUrgentBody
  programs := [
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19081) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19082) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19083) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19084) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19085) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19086) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19087) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19088) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19089) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19090) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19091) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19092) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19093) rfl rfl]
  aligned := rfl
noncomputable def caTaxInterest : Chapter where
  required := Required.caTaxInterestBody
  programs := [
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19101) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19104) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .auditorDelayCA19105) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19107) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19108) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19109) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19110) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .hardshipCA19112) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19113) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19114) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19116) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19117) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_19120) rfl rfl]
  aligned := rfl
noncomputable def caDisclosure : Chapter where
  required := Required.caDisclosureBody
  programs := [
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19191) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19192) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .auditedCA19193) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19194) rfl rfl]
  aligned := rfl
noncomputable def caDelinquency : Chapter where
  required := Required.caDelinquencyBody
  programs := [
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca19195) rfl rfl]
  aligned := rfl
noncomputable def caRecoverChecks : Chapter where
  required := Required.caRecoverChecksBody
  programs := [
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca19411) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19412) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19413) rfl rfl]
  aligned := rfl
noncomputable def caCollections : Chapter where
  required := Required.caCollectionsBody
  programs := [
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19201) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19202) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19203) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19204) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19205) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19206) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19207) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19208) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19209) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca19221) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca19222) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19223) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19224) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca19225) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca19226) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca19231) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca19232) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca19233) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca19234) rfl rfl,
    install (Registered.SectionDecisionsEnactDrinkTaxes.everyParagraph .readCA_19235) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19236) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19251) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19252) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca19253) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca19254) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19255) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .roundCreditOrDemandCA19256) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca19262) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca19263) rfl rfl,
    install (Registered.StateProcedureElectronicEarningsOrder.everyParagraph .ca19264) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca19265x5) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19266) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19280) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19281) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19282) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .report2002CA19283) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19285) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19286) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19287) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19288) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .trustPaymentCA19289) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .calRegCA19290_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .additionalResourcesCA19290) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca19291) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19294) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19295x1) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_19295_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_19295) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19296) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19297) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19298) rfl rfl]
  aligned := rfl
noncomputable def caITAdditions : Chapter where
  required := Required.caITAdditionsBody
  programs := [
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19131) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca19131x5) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19132) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca19132x5) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19133) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca19134) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19135) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .californiaPercentages) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .actOf2005) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .actOf2007) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .prior1998) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .californiaPeriods) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .millionBarrier) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .otherStateChange) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .ftbError) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca19138) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19141x2) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .certificationCA19141) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19141x5) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19141x6) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .addition19142) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .measured19144) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .cutoff19145) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .safe19147) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .seasonal19148) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .limited19149) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .penalty19150) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .revoked19151) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19161) rfl rfl,
    install (Registered.everyHouseholdParagraph .teacherCreditPeriod) rfl rfl,
    install (Registered.everyHouseholdParagraph .ordinaryFTB) rfl rfl,
    install (Registered.everyHouseholdParagraph .reportableShortCA) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19166) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19167) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19168) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19169) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19170) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19171) rfl rfl,
    install (Registered.everyHouseholdParagraph .statePartnerMonths) rfl rfl,
    install (Registered.everyHouseholdParagraph .stateHolderMonths) rfl rfl,
    install (Registered.everyHouseholdParagraph .lateListFTB) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19175) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19176) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_19177) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_19178) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca19179) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19180) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_19181) rfl rfl,
    install (Registered.everyHouseholdParagraph .adviserFailureFTB) rfl rfl,
    install (Registered.everyHouseholdParagraph .missingDonorStatement) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19183) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19184) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19185) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19186) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19187) rfl rfl]
  aligned := rfl
noncomputable def caCompanyFiles : Chapter where
  required := Required.caCompanyFilesBody
  programs := [
    install (Registered.everyHouseholdParagraph .k1State) rfl rfl,
    install (Registered.everyHouseholdParagraph .chapterChange) rfl rfl,
    install (Registered.everyHouseholdParagraph .extendCorpCA) rfl rfl,
    install (Registered.everyHouseholdParagraph .corporateBankruptcy) rfl rfl]
  aligned := rfl
noncomputable def caFileForm : Chapter where
  required := Required.caFileFormBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[101]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[107]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[108]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[109]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[100]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[120]'(by decide +kernel))) rfl rfl,
    install (Registered.everyHouseholdParagraph .auditReportCA) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[118]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[68]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[116]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[110]'(by decide +kernel))) rfl rfl,
    install (Registered.everyHouseholdParagraph .adviserCA) rfl rfl]
  aligned := rfl
noncomputable def caInfoReports : Chapter where
  required := Required.caInfoReportsBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec18631) rfl rfl,
    install (Registered.everyHouseholdParagraph .checkCashing) rfl rfl,
    install (Registered.everyHouseholdParagraph .wageCollection) rfl rfl,
    install (Registered.everyHouseholdParagraph .distribute565) rfl rfl,
    install (Registered.everyHouseholdParagraph .return568) rfl rfl,
    install (Registered.everyHouseholdParagraph .stateTrustDetail) rfl rfl,
    install (Registered.everyHouseholdParagraph .stateOwnerDetail) rfl rfl,
    install (Registered.everyHouseholdParagraph .interestInState) rfl rfl,
    install (Registered.everyHouseholdParagraph .coopFTB) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec18642) rfl rfl,
    install (Registered.everyHouseholdParagraph .boatFTB) rfl rfl,
    install (Registered.everyHouseholdParagraph .agencyContracts) rfl rfl,
    install (Registered.everyHouseholdParagraph .listFTB) rfl rfl,
    install (Registered.everyHouseholdParagraph .benefitStatement) rfl rfl,
    install (Registered.everyHouseholdParagraph .originalIssue) rfl rfl]
  aligned := rfl
noncomputable def caHealthMandate : Chapter where
  required := Required.caHealthMandateBody
  programs := [
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61000) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_61001) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61005) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61010) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61015) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61020) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61023) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61025) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61030) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .collectedCA61035) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_61040) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61045) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .healthPlan61050) rfl rfl]
  aligned := rfl
noncomputable def caITPayment : Chapter where
  required := Required.caITPaymentBody
  programs := [
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19001) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19002) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_19004) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .payeeCA19005) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19006) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19007) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19008) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca19009) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .consequencesCA19010) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca19011) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca19011x5) rfl rfl]
  aligned := rfl
noncomputable def caBradley : Chapter where
  required := Required.caBradleyBody
  programs := [
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7200) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7201) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7202x1) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7202_RTC7202_200324_16) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_7202_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_7202_8) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7203_1_RTC7203_1_200461010) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .byReferenceCA7203_2) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7203_RTC7203_200324_18) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7203x5v19819515) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7203x5v19969401) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7204_03_RTC7204_03_20053911) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7204x1) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7204) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7204_2_RTC7204_2_19928025) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7204x3) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7204x4) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7205_1_RTC7205_1_200277542) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7205) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7207) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7209) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7210) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7211) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7212) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7213_RTC7213_20248421) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7221) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7222) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7223) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7224) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7225) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7226) rfl rfl]
  aligned := rfl
noncomputable def caDistricts : Chapter where
  required := Required.caDistrictsBody
  programs := [
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7251x1) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7251) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7252) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7253) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7254) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7261) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7262x2) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7262) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7262x3) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7263) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7265) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7267) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7269) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7270) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7270x5) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7271x1) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7271) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7272) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7273x2) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7273) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7274) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7275) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7276) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7277) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7279) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7279x5) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7279x6) rfl rfl]
  aligned := rfl
noncomputable def caPermit : Chapter where
  required := Required.caPermitBody
  programs := [
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7231_RTC7231_19976526) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7232_RTC7232_2007661) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .protectedHireCA7233) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7234_RTC7234_1996104248) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7235_RTC7235_20135002) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7236_RTC7236_20135004) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_7237) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_7238) rfl rfl]
  aligned := rfl
noncomputable def caExtra : Chapter where
  required := Required.caExtraBody
  programs := [
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7280_RTC7280_20049361_5) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7280_5_RTC7280_5_19876653) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7281_RTC7281_19711) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_7282) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7282x3) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .boardCollectionCA7283) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7283_5_RTC7283_5_20049362) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_7283_51) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_1_RTC7284_1_19966922) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_10_RTC7284_10_2021615415) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_10_RTC7284_10_2021615416) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_12_RTC7284_12_2018611) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_7284_13) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .remainderCA7284_14) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_15_RTC7284_15_2018611) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .endActCA7284_16) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_RTC7284_19904666) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_7284_2) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_3_RTC7284_3_20122133) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_7284_4) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_5_RTC7284_5_20192381) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_6_RTC7284_6_2021615413) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_7_RTC7284_7_2021615414) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_7284_8) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7284_9_RTC7284_9_2018611) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7285) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7285x3) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7285x5) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7285x8) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7285x9) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7285x91) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7285x92) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x01) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x02) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x03) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x20) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x21) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x24) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x25) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x26) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x27) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x28) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x30) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x31) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x32) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x33) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x34) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x35) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x36) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x37) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x38) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x40) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x43) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x44) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x45) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x48) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x50) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x52) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x55) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x59) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x60) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7286x65) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x70) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x75) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x80) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7286x90) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7287_10_RTC7287_10_199014111) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x11) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x12) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x13) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x14) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x15) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x16) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x17) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x18) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x19) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7287_RTC7287_199014111) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7287_2_RTC7287_2_199014111) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x20) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x22) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x24) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x25) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x26) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x27) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x28) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x29) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x30) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7287x31) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_7287_4) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7287_6_RTC7287_6_199014111) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_7287_8) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_7287_9) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7288_1_RTC7288_1_199110242) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7288_2_RTC7288_2_199110242) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7288_3_RTC7288_3_20012517) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7288_4_RTC7288_4_199110242) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_7288_5) rfl rfl,
    install (Registered.IncomeDeductionsSeniorCounty.everyParagraph .secCA_7288_6_RTC7288_6_199110242) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7290) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7290x5) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x2) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x3) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x4) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x41) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x42) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x43) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x5) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x6) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x8) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x9x1) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7292x9x2) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7293) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7294x1) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7294x2) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7294) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7294x3) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7294x4) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7294x5) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7294x7) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7295) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7296) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7297) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7298) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7299) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7300x1) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7300) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7300x3) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7300x4) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7300x5) rfl rfl,
    install (Registered.StateProcedureIncomeCreditInterest.everyParagraph .ca7300x6) rfl rfl]
  aligned := rfl
noncomputable def caParcelRule : Chapter where
  required := Required.caParcelRuleBody
  programs := [
    install (Registered.SingleDecisions.everyParagraph .contextCA101) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_102) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_103) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase104) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase105A) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase105B) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase106A) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase106B) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_107_10) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107_2) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107_3) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107_4) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107_6) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107_7) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107_8) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .publicLease107_9) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_108) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_109) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .machineCA109_5) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase109_6) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase110_1) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase110) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_110_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_115) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .platCA116) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_117) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_118) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .sittingCA119) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_121) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .revenueDistrictCA122) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase123) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_124) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .currentRollCA125) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase126) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_128) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase129) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase130) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase134) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .assetBase135) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .rollEntriesCA136) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords155_20) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_155) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_155_3) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_156) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .regulationSalesCA158) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_160) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords162_1) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords162) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_162_5) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords163) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords163_5) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords164) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords166) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords167) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords168_1) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords168) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_168_5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_169) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .damagedRoll170_1) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .damagedRoll170) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .damagedRoll171) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .damagedRoll171_5) rfl rfl,
    install (Registered.BusinessCreditsExciseDistributor.everyParagraph .damagedRoll172_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_172) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .toAgencyCA175) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords177) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords181) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_182) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_182_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_183) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_184) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .countyRecords185) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_187) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_187_5) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_188) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_188_5) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .outreach86CA189) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_190) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_191) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca194x1) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_194_2) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca194) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_194_3) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_194_4) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_194_5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_194_8) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_194_9) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_195_1) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x100) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x101) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_102) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x103) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x104) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_105) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x106) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x107) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_108) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x109) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x110) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_111) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x112) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x116) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_117) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x118) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x120) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_121) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x122) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x123) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_124) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x125) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x128) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_129) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x130) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x131) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_132) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x133) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x134) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_135) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x136) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x137) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_138) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x139) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x140) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_141) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x142) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x143) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_144) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x145) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x164) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_165) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x166) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x167) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_168) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x169) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x170) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_171) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x172) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x176) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_177) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x178) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_195) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_3) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_4) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_6) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_7) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_71) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_72) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_73) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_77) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_78) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_79) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_80) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_81) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_82) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_83) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_84) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_85) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_86) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_87) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_88) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_89) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_90) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_91) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x92) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_93) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x94) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x95) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_96) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x97) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca195x98) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_195_99) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_3) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca196x4) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_5) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca196x6) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_61) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_62) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_63) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_65) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_66) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_67) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_7) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_8) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_9) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_91) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_92) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_196_93_RTC196_93_199533) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_196_93_RTC196_93_199543) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_196_93_RTC196_93_199553) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_94) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_95) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_96) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_97) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_98) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_196_99) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca197x1) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_197_2) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca197) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_197_3) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_197_4) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_197_5) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_197_6) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_197_8) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_197_9) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_198_1) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_198) rfl rfl]
  aligned := rfl
noncomputable def caParcelReview : Chapter where
  required := Required.caParcelReviewBody
  programs := [
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax80) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_81) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_82) rfl rfl]
  aligned := rfl
noncomputable def caParcelNotice : Chapter where
  required := Required.caParcelNoticeBody
  programs := [
    install (Registered.SingleDecisions.everyParagraph .reportChangeCA90) rfl rfl]
  aligned := rfl
noncomputable def caParcelLevy : Chapter where
  required := Required.caParcelLevyBody
  programs := [
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax93) rfl rfl]
  aligned := rfl
noncomputable def caParcelShare : Chapter where
  required := Required.caParcelShareBody
  programs := [
    install (Registered.SectionDecisions.everyParagraph .readCA_100_01) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .suspendedCA100_05) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .localShare100_06) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .localShare100_11) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_100_2) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .powerUnit100) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_100_3_RTC100_3_199411673) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_100_3_RTC100_3_19976351) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_100_4) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .localShare100_6) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .localShare100_7) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .powerUnit100_9) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .powerUnit100_95) rfl rfl,
    install (Registered.BusinessCreditsMovableProperty.everyParagraph .powerUnit100_96) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax95z2) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax95) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax95z3) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax95z31) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax95z35) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_95_4) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax95z5) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax95z50) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax95z60) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z1) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z11) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z15) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z16) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z165) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z18) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_96_19) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z2) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z21) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z22) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z23) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_96_24) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_96_25) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_96_27) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z3) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z31) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z4) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z5) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_96_52) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z6) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_96_7) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax96z8) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_96_81) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z1) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z2) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z21) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_97_22) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z23) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z3) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z31) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z313) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_97_32) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z33) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z34) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_97_35) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z36) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .residualBenefitCA97_361) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z37) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_97_38) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z39) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z4) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_97_401) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z41) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z44) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z45) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z46) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z68) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z69) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z70) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z71) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z72) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z73) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_97_75) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z76) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_97_77) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z78) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax97z81) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax98z01) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax98z02) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_98_03) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax98z1) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .passthroughCA98_2) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax98) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax99z01) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax99z02) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax99z03) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax99z1) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .earlierChangeCA99_2) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax99) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax99z3) rfl rfl]
  aligned := rfl
noncomputable def caShopRoles : Chapter where
  required := Required.caShopRolesBody
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6001) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6002) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6003) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6004) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6005) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_6006_1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6006v19879153) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6006v2026232) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6006_3) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6006x5) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6006_6) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6007) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6007_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6008) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6009_1) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6009_RTC6009_19652) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6009x2) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6009v2026233) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca6009x5) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_6010_1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x10) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6010_11) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x15) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010v19879154) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010v2026235) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x3) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x30) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6010_4) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6010_40) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca6010x5x1) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca6010x5v19651960) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca6010x5v2026236) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x50) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x6) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x65) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6010_7) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x8v20252116) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x8v20252117) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x9v198212742) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6010x9v2026238) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6011x1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6011) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012x1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012x2) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012x3v20253546) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012x3v20253547) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .carrierSavedCA6012_5) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012x6) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012x7) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012x8) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6012x9) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6013) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6014) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6015) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6016x1) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6016_RTC6016_194136) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6016x2) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6016v2026239) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6016_3) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6016_5) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6017) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6018x1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6018x10) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6018) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6018x2) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6018_4) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6018_5) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6018x6) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6018_7) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6018_8) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6019) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6020) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6021) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .wheelsCA6022) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6023) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6024) rfl rfl]
  aligned := rfl
noncomputable def caShopStreamlined : Chapter where
  required := Required.caShopStreamlinedBody
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6025) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6026) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6027) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6028) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6029) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6030) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6031) rfl rfl]
  aligned := rfl
noncomputable def caShopFacilitated : Chapter where
  required := Required.caShopFacilitatedBody
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6040) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6041_1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6041x2) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6041) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6041x5) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6041x6) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6042) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6043_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_6043) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6044) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6045) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_6046) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6047) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6049x5) rfl rfl]
  aligned := rfl
noncomputable def caShopEmissions : Chapter where
  required := Required.caShopEmissionsBody
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6263) rfl rfl]
  aligned := rfl
noncomputable def caShopSellerExemptions : Chapter where
  required := Required.caShopSellerExemptionsBody
  programs := [
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6381) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6384) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6385v20234421) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6385v20234422) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6386) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6387) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6388) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .affidavitCA6388_3) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6388x5v20234271) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6388x5v20234272) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_6390) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_6391) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6396) rfl rfl]
  aligned := rfl
noncomputable def caShopUseExemptions : Chapter where
  required := Required.caShopUseExemptionsBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6401) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6402) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_6403) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6404) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6405) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6406v196924) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6406v20262318) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_6407) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_6408) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_6409) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6410) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6411) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6414) rfl rfl]
  aligned := rfl
noncomputable def caShopApprovals : Chapter where
  required := Required.caShopApprovalsBody
  programs := [
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6421) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_6422_1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6423) rfl rfl]
  aligned := rfl
noncomputable def caShopPeriod : Chapter where
  required := Required.caShopPeriodBody
  programs := [
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6451) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6452x05) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6452x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6452x2) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6452) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6453) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6454) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6455) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca6456) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6457) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6459) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6459x5) rfl rfl]
  aligned := rfl
noncomputable def caShopAdvance : Chapter where
  required := Required.caShopAdvanceBody
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6470) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6471) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6471x4) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6471x6) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6472) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6473) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6474) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6476) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6477) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6478) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6479) rfl rfl]
  aligned := rfl
noncomputable def caShopBanking : Chapter where
  required := Required.caShopBankingBody
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6479x3) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6479x31) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6479x4) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6479x5) rfl rfl]
  aligned := rfl
noncomputable def caShopSupplier : Chapter where
  required := Required.caShopSupplierBody
  programs := [
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6480x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6480x2) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6480) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_6480_3) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6480x4) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6480x6) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6480x7) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6480x9) rfl rfl]
  aligned := rfl
noncomputable def caShopService : Chapter where
  required := Required.caShopServiceBody
  programs := [
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6481) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6482) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6483) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6484) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6485x1) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6485) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6486) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6487x05) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6487x06) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6487x07) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6487_1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6487x2) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6487) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6487x3) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6488) rfl rfl]
  aligned := rfl
noncomputable def caShopAddition : Chapter where
  required := Required.caShopAdditionBody
  programs := [
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca6591) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6591x3) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6591x5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6591x6) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6592) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_6592_5) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6593) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6593x5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6594) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6596) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6597) rfl rfl]
  aligned := rfl
noncomputable def caShopRecovery : Chapter where
  required := Required.caShopRecoveryBody
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6701) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca6702) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca6703) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca6704) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6711) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6712) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6713) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6714) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6715) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca6736) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca6737) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca6738) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca6739) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6740) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6756) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6757) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6776) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6777) rfl rfl,
    install (Registered.StateProcedureCalamityRelief.everyParagraph .ca6778) rfl rfl,
    install (Registered.StateProcedureFuelLienPriority.everyParagraph .ca6796) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6797) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6798) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6799) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6811) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca6812) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6813) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6814) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6815) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6826) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6827) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6828) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6829) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6829x5) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6830) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6831) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6832) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6832_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6832_6) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6833) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6834) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6835) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6850) rfl rfl]
  aligned := rfl
noncomputable def caShopOverpaid : Chapter where
  required := Required.caShopOverpaidBody
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6901) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6901x5) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6902x1) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6902x10) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6902) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6902x2) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6902_3) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6902x4) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6902x5) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6902x6) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6902x7) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6902x8) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6902x9) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6903) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6904) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6905) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6906) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6907) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6908) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6909) rfl rfl]
  aligned := rfl
noncomputable def caShopAgency : Chapter where
  required := Required.caShopAgencyBody
  programs := [
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7051x1) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca7051) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7051x2) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7051x3v1998151) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7051x3v20262319) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca7051x5) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca7052) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7053) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7054) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7055) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7056) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7056x5) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7056x6) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7057) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7057x5) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_7058) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7060) rfl rfl]
  aligned := rfl
noncomputable def caShopList : Chapter where
  required := Required.caShopListBody
  programs := [
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7063) rfl rfl]
  aligned := rfl
noncomputable def caShopAmnesty : Chapter where
  required := Required.caShopAmnestyBody
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_7070) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7071) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca7072) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca7073) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca7074) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7075) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7076) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .promotionCA7077) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .salesLettersCA7078) rfl rfl]
  aligned := rfl
noncomputable def caShopRights : Chapter where
  required := Required.caShopRightsBody
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_7080) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7081) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_7082) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7083) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7084) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7085) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .simpleCA7086) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7087) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7088) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7089) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7090) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7091) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca7092) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7093x5) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7093x6v202247410) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca7093x6v202247411) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7094x1) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7094) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_7095) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7096) rfl rfl,
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca7097) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7098) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7099x1) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7099) rfl rfl]
  aligned := rfl
noncomputable def caShopRevenue : Chapter where
  required := Required.caShopRevenueBody
  programs := [
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7101) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7101_3) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7102x1) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7102) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7103) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7104_1) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7104x2) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7104) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7104x3) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7104x4) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7105x1) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7105) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7106) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .appropriationCA7107) rfl rfl]
  aligned := rfl
noncomputable def caShopOffense : Chapter where
  required := Required.caShopOffenseBody
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca7152) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7153) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_7153_5) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7153x6) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7154) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca7155) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7156) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7157) rfl rfl]
  aligned := rfl
noncomputable def caShopPreclusion : Chapter where
  required := Required.caShopPreclusionBody
  programs := [
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_7176) rfl rfl]
  aligned := rfl
noncomputable def caITRights : Chapter where
  required := Required.caITRightsBody
  programs := [
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21001) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21002) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21003x1) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca21003) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21003x5) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21004) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21005) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21006) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21007) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca21008) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca21009) rfl rfl,
    install (Registered.StateProcedureExciseAuditDuties.everyParagraph .ca21010) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21011) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21012) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21013) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21014) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21015) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21015x5) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21015x6) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21016) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21017) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21018) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21019) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21020) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21021) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21022) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21023) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21024) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21025) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21026) rfl rfl,
    install (Registered.StateProcedureConferenceRights.everyParagraph .ca21027) rfl rfl,
    install (Registered.StateProcedureExciseErrorExpense.everyParagraph .ca21028) rfl rfl]
  aligned := rfl
noncomputable def caITAmnesty : Chapter where
  required := Required.caITAmnestyBody
  programs := [
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_19730) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_19731) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19732) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19733) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_19734) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19735) rfl rfl,
    install (Registered.StateProcedureCriminalCourtRulemaking.everyParagraph .ca19736) rfl rfl,
    install (Registered.SingleDecisionsSpecificTradeFromCA_6043.everyParagraph .byCA_19738) rfl rfl]
  aligned := rfl
noncomputable def caITClose : Chapter where
  required := Required.caITCloseBody
  programs := [
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19441) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19442) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca19443) rfl rfl]
  aligned := rfl
noncomputable def caDeath : Chapter where
  required := Required.caDeathBody
  programs := [
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .gifts13301) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .pickup13302) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .mandate13303) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .multi13303) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .credit13304) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13401) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory13402) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13403) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13404) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13405) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13406) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13407) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13408) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13409) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13410) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13411) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory13501) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13502) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13503) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13504) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13510) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory13516) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13517) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13518) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13519) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13520) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .personalDebtCA13530) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13531) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13532) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .remittanceCA13533) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13534) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory13550) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13551) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .collectAsTaxCA13552) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13555) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .copyBondCA13556) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13557) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13560) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13561) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13562) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory13563) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13601) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory13610) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13615) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_13616) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13617) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13620) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13621) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13622) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13680) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13681) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13682) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .interstateSuitCA13683) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13684) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13801) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13810_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13810) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .uniformConstructionCA13810_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .uniformCompromiseCA13810_3) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13810_4) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_1) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_10) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .uniformDomicileCA13820_11) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .titleInterstateCA13820_12) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_13) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13820) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_2) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_3) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_4) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_5) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_6) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13820_7) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13820_8) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13820_9) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13830_1) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13830_10) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13830_11) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13830_12) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13830_13) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory13830) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13830_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13830_3) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13830_4) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13830_5) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13830_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .federalEvidenceCA13830_7) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_13830_8) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13830_9) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_14000) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_14001) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_14002) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14010) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14011) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14012) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14013) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .controllerCA14101) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .employingCA14102) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .ruleMakingCA14103) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .requestedLawCA14104) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory14151) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .hearingsCA14201) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory14202) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory14203) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14204) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14205) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14206) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory14251) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14252) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_14301) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory14302) rfl rfl]
  aligned := rfl
noncomputable def caSkip : Chapter where
  required := Required.caSkipBody
  programs := [
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .titleLawCA16700) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_16701) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16702) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_16703) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_16704) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory16710) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory16720) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory16721) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_16722) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory16730) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16731) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_16732) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16733) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16734) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16750) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16751) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16752) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .beneficiaryCA16753) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16760) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16761) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16800) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16810) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16820) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16821) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16830) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16850) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16851) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16852) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16860) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16861) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16862) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16870) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16880) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_16881) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16890) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .officeCA16900) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .gstEmployeesCA16901) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .gstRegulationCA16902) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16903) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16904) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .selfAppearCA16905) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .estateHistory16910) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_16911) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .clearedCA16950) rfl rfl]
  aligned := rfl
noncomputable def caWages : Chapter where
  required := Required.caWagesBody
  programs := [
    install (Registered.everyHouseholdParagraph .payeeIdentification) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec18662) rfl rfl,
    install (Registered.everyHouseholdParagraph .wageTable) rfl rfl,
    install (Registered.everyHouseholdParagraph .backupPayment) rfl rfl,
    install (Registered.everyHouseholdParagraph .calendarChange) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec18666) rfl rfl,
    install (Registered.everyHouseholdParagraph .certificateReview) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec18668) rfl rfl,
    install (Registered.everyHouseholdParagraph .successorOfPayer) rfl rfl,
    install (Registered.everyHouseholdParagraph .personalProperty) rfl rfl,
    install (Registered.everyHouseholdParagraph .electronicBank) rfl rfl,
    install (Registered.everyHouseholdParagraph .successivePayments) rfl rfl,
    install (Registered.everyHouseholdParagraph .unremittedAmount) rfl rfl,
    install (Registered.everyHouseholdParagraph .missingEmployer) rfl rfl,
    install (Registered.everyHouseholdParagraph .agentRemittance) rfl rfl,
    install (Registered.everyHouseholdParagraph .refundRouting) rfl rfl,
    install (Registered.everyHouseholdParagraph .serveState) rfl rfl,
    install (Registered.everyHouseholdParagraph .wageLenderCA) rfl rfl]
  aligned := rfl
noncomputable def caInsurer : Chapter where
  required := Required.caInsurerBody
  programs := [
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12001) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12002) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12003) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12004) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .taxesAssessedOrAssessableCA12005) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12006) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12007) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12008) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12009) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12071) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12072) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12073) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12074) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12075) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12076) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12077) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12078) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12101) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12102) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12103) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12104) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12105) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12106) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12107) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12201) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .transitionalCA12202_1) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12202) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12203) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12204) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12205) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .housingInsurer12206B) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .housingInsurer12206C) rfl rfl,
    install (Registered.BusinessCreditsElectingS.everyParagraph .housingInsurer12207) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12208) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12209) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12210) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12221) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12222) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12231) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12232) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12240) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12241) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .managedOperativeCA12242) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12251) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12253) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12254) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12255) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12256) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12257) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12258) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12259) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierPremium12260) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12281) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12287) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .retaliatoryAssessCA12288) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12289) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12301) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12302) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12303) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12304) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12305) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12306) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12307) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12411) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12412) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12413) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12414) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12421) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12422) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12423) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12424) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12425) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12426) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12427) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12428) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12429) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12430) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12431) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12432) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12433) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12434) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12435) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12491) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12492) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12493) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12494) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .businessEndCA12495) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12601) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12602) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12631) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12631_5) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12632) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12633) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12634) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12635) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12636) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12636_5) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12637) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12676) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12677) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12678) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12679) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12680) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12681) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12682) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12691) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12801) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12802) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12803) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12832) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .territorialJurisdictionCA12833) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .suspensionProofCA12834) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12951) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .believedIllegalCA12952) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12977) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_12978) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca12979) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12980) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12981) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12982) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12983_1) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12983) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_12983_5) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn12984) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .antiInjunctionCA13101) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca13102) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_13103) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_13104) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13105) rfl rfl,
    install (Registered.StateProcedureClaimToRecover.everyParagraph .ca13106) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13107) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca13108) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_13151) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .drawFundCA13152) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13153) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13170) rfl rfl]
  aligned := rfl
noncomputable def caDirectInsurance : Chapter where
  required := Required.caDirectInsuranceBody
  programs := [
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .nonadmittedNameCA13201) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn13203) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn13210) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn13220) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_13221) rfl rfl,
    install (Registered.BusinessCreditsInsurancePremiumBill.everyParagraph .carrierReturn13222) rfl rfl]
  aligned := rfl
noncomputable def caPlanExempt : Chapter where
  required := Required.caPlanExemptBody
  programs := [
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_17631) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_17632) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17635) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_17636) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17637) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_17638) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17639) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17640) rfl rfl]
  aligned := rfl
noncomputable def caCommonDisclosure : Chapter where
  required := Required.caCommonDisclosureBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17671) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_17677) rfl rfl]
  aligned := rfl
noncomputable def caExemptEntity : Chapter where
  required := Required.caExemptEntityBody
  programs := [
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701a) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .publicBankCA23701aa) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701b) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701c) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701d) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701e) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701f) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701g) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701h) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701i) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701j) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701k) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701l) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701n) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701p) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701r) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701s) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701t) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701u) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701v) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701w) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23701x) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_23701y) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23701z) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23702) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23703) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23703z5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23703z7) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23704) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_23704_3) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23704z4) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23704z5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23704z6) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23705) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_23706) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23707) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23708) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23709) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_23710) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax23711) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax23711z4) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .instrumentalityIncomeCA23711_5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23712) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23731) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23732) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23734) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23735) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23736z1) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23736) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23736_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_23736_3) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_23736_4) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23737) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23740) rfl rfl,
    install (Registered.SingleDecisionsSpecificIncomeFromCA_23736_3.everyParagraph .byCA_23741) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .authority23771) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .exemptState) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .authority23774) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .authority23775) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .authority23776) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .authority23777) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .authority23778) rfl rfl]
  aligned := rfl
noncomputable def caAssetPools : Chapter where
  required := Required.caAssetPoolsBody
  programs := [
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24870) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24871) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24872) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24872z4) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24872z6) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24872z7) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24873) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24874) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24875) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24876) rfl rfl]
  aligned := rfl
noncomputable def caPersonalIncentives : Chapter where
  required := Required.caPersonalIncentivesBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .californiaRates) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .levyIncome) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .californiaHead) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .millionSurtax) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .halfMarried) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .californiaSurvivor) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .table17048) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17049) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17052_1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17052_10) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17052_11) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17052_12) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17052_2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17052) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17052_25) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17052_6) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z12) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z30) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z40) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z42) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17053_5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z6) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z64) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z7) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z71) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z73) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17053_75) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z80) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z82) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z85) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z87) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z88z5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z91) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z92) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z95) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z98z1) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z98) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17053z98z3) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17053_99) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17054_1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17054) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17054_5) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17054_7) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17055) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_17056) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_17057_5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17058y20269313) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17058y5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax17059z2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17061) rfl rfl]
  aligned := rfl
noncomputable def caFirmIncentives : Chapter where
  required := Required.caFirmIncentivesBody
  programs := [
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23608) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23609) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_23610_4) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23610z5y20269314) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23610z5y5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23621) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23624) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23626) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23628) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23629) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23630) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23636) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23640) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23642) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23663) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23664) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23682) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23685) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23687) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23688z5) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23689) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23691) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23692) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23695) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23696) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23698z1) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23698) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23698z3) rfl rfl]
  aligned := rfl
noncomputable def caTiming : Chapter where
  required := Required.caTimingBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17551) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17552) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17552z3y20023422) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17552z3y20023522) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17553) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_17555) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_17556) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17559) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17560) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17560_5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17561) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17563z5y20023424) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17563z5y20023524) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17563z51) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17564) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17565) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .retainedLifeRuleCA17567) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17570) rfl rfl]
  aligned := rfl
noncomputable def caResources : Chapter where
  required := Required.caResourcesBody
  programs := [
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .resident17681) rfl rfl]
  aligned := rfl
noncomputable def caFirmTiming : Chapter where
  required := Required.caFirmTimingBody
  programs := [
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24631) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24632) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24633) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24633z5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24634) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24636) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24637) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24651) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24652) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24652z5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24652z6) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24654) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24661) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24661z3) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_24661_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .livestockCA24661_5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24661_6) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24667) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_24668_1) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .retainedForFirmCA24670) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24672) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_24673) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24673z2) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24674) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24675) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24676) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24676z5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24677) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24678) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_24679) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24681) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24682) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24685) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24685z5) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .state24688) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24689) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24690) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24691) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24692) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24693) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .state24694) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .state24701) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .state24708) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24710) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24721) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24725) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24726) rfl rfl]
  aligned := rfl
noncomputable def caFirmResources : Chapter where
  required := Required.caFirmResourcesBody
  programs := [
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .mine24831) rfl rfl]
  aligned := rfl
noncomputable def caTrustees : Chapter where
  required := Required.caTrusteesBody
  programs := [
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17731) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17731_5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17732) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17733) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_17734) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17734_6) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17736) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17737) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17742) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17743) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17744) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_17745_1) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17745) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17751) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17752) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_17755) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17760) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17760_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17779) rfl rfl]
  aligned := rfl
noncomputable def caPartner : Chapter where
  required := Required.caPartnerBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17851) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17851_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17853) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17854) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17855) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17856) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17857) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17858) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17859) rfl rfl]
  aligned := rfl
noncomputable def caUnrelatedTrust : Chapter where
  required := Required.caUnrelatedTrustBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17651) rfl rfl]
  aligned := rfl
noncomputable def caSmallFirm : Chapter where
  required := Required.caSmallFirmBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope23800) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23800z5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23801) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23802) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23802z5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23803) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_23804) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23806) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_23807) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .excludeCA23808) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23809) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23811) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23813) rfl rfl]
  aligned := rfl
noncomputable def caIncomeCompanies : Chapter where
  required := Required.caIncomeCompaniesBody
  programs := [
    install (Registered.CorporateEarnings.everyParagraph .source23501) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .offset23503) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .move23504) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_23561) rfl rfl]
  aligned := rfl
noncomputable def caTwoRates : Chapter where
  required := Required.caTwoRatesBody
  programs := [
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24251) rfl rfl]
  aligned := rfl
noncomputable def caDeferredPay : Chapter where
  required := Required.caDeferredPayBody
  programs := [
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24601) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24602) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24611) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_24612) rfl rfl]
  aligned := rfl
noncomputable def caStock : Chapter where
  required := Required.caStockBody
  programs := [
    install (Registered.CorporateEarnings.everyParagraph .individual173211) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .individual17321) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .notice17322) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .blocked173225) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .california17323) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .reit17324) rfl rfl]
  aligned := rfl
noncomputable def caCorpStock : Chapter where
  required := Required.caCorpStockBody
  programs := [
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .choice244511) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .company24451) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .substitute24452) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .notice24453) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .corporation244541) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .foreign24454) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .deemed24455) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .source24456) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .green24457) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .bank24458) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .california24459) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .transition24461) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .transfer24465) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .substituted24471) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .blocked244715) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .discharge24472) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .district24473) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .local24481) rfl rfl]
  aligned := rfl
noncomputable def caOtherState : Chapter where
  required := Required.caOtherStateBody
  programs := [
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec18001) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec18002) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_18003) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec18004) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec18005) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec18006) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_18007) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_18008) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_18009) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_18011) rfl rfl]
  aligned := rfl
noncomputable def caLP : Chapter where
  required := Required.caLPBody
  programs := [
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17935) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17936) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17937) rfl rfl]
  aligned := rfl
noncomputable def caLLC : Chapter where
  required := Required.caLLCBody
  programs := [
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17941) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17942) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_17943) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17944) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17946) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17947) rfl rfl]
  aligned := rfl
noncomputable def caLLP : Chapter where
  required := Required.caLLPBody
  programs := [
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17948_2) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17948) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17948_3) rfl rfl]
  aligned := rfl
noncomputable def caPTE : Chapter where
  required := Required.caPTEBody
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19900) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19902) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19904) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19906) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_19907) rfl rfl]
  aligned := rfl
noncomputable def caNextPTE : Chapter where
  required := Required.caNextPTEBody
  programs := [
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19910) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19912) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19914) rfl rfl,
    install (Registered.StateProcedureRegionalRecordAccess.everyParagraph .ca19916) rfl rfl]
  aligned := rfl
noncomputable def caCorporateExclusions : Chapter where
  required := Required.caCorporateExclusionsBody
  programs := [
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24320) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24321) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .merger24322) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24323) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24324) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24325) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24326) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .state24327) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24329) rfl rfl]
  aligned := rfl
noncomputable def caFirmExtra : Chapter where
  required := Required.caFirmExtraBody
  programs := [
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24401) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .disallowed24402) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24403) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24404) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24405) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24406) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24406z5) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .surplusCA24406_6) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .organizationCA) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .definitionCA) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .electionCA) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .dividends24410) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .receipts24411) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24414) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24415) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24416z1) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24416) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24416z21) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24416_22) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24416z23) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24416z24) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24416z3) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24416z4) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24416z7) rfl rfl]
  aligned := rfl
noncomputable def caFirmCannot : Chapter where
  required := Required.caFirmCannotBody
  programs := [
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_24421) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24422) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24422z3) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24424) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .costs24425) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24426) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24427) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .state24428) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24429) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24430) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24431) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24434) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24436z1) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24436z5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24437) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24438) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .conversionCA) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24440) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_24441) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24442) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24442_5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24443) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24447) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24448) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24449) rfl rfl]
  aligned := rfl
noncomputable def caItemized : Chapter where
  required := Required.caItemizedBody
  programs := [
    install (Registered.IncomeDeductions.everyParagraph .olderFederalLaw) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .adoptDeductions) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17201z2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17201_3) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .california17201_4) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .california17201_5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17201_6) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .educationCoordinationCA17201_7) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17202) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17203) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17204_2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17204) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17206) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z11) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z12) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z13) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17207_14) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z2) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z3) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z4) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z6) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z7) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17207z8) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17208_1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17209) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17215_1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17215) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .disapplyHSA) rfl rfl,
    install (Registered.RealtyCollections.everyParagraph .statePropertyTaxes) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17222) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17224) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17225) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17228) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_17230) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17240) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_17241) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17250_1) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17250_2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17250) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17250_5) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17255) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .oldVehicleCA17256) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .california17257_2) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .california17257) rfl rfl,
    install (Registered.IncomeDeductionsVoluntaryGifts.everyParagraph .california17257_4) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17260) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17269) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17270) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17271) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17273) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17274) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17275) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17275_2) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17275_4) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17275_5) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17275_6) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17276z1) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17276) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17276_21) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_17276_22) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17276_23) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17276_24) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17276z3) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17276z4) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17276z7) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17278) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_17278_5) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17279z4) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .disasterCA17279_6) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17280) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17282) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17286) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17287) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17299_8) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax17299z9) rfl rfl]
  aligned := rfl
noncomputable def caFirmCosts : Chapter where
  required := Required.caFirmCostsBody
  programs := [
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_24341) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24343z1) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24343z2) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24343) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24343_3) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24343z5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24343_7) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_24343_8) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .offsets24344) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24344z5) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .olderRevisionCA24344_7) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24345) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_24345_5) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_24345_6) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_24345_7) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24346) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z10) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z11) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z12) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z13) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z14) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24347) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z4) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z6) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z7) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z8) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24347z9) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24348) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24349z1) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .restriction243492) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24349) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24350) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24351) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24352) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24352z5) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24353) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24354z1) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24354) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24355) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .alaskaCA24355_3) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .rentToOwnCA24355_4) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_24355_5) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24356z1) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24356) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24357z1) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24357z10) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24357z2) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24357) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_24357_3) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24357z4) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .barredOrgCA24357_5) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_24357_6) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24357z7) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24357z8) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24357z9) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24358) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24359z1) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24359) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24360) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24361) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24362) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .debtObligationCA24363) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24363z5) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_24364) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24365) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24368z1) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24369) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24369z4) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_24370) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24372z3) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24372z5) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_24373) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24377) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24379) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24382) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24383) rfl rfl]
  aligned := rfl
noncomputable def caExcluded : Chapter where
  required := Required.caExcludedBody
  programs := [
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17131_1) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_17131_10) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_17131_11) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17131_12) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17131_13) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17131_14) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17131_15) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17131z16) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17131z17) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17131_18) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17131_2) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17131z20) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17131) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17131_21) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17131_22) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17131_3) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17131_4) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17131_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17131_6) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17131_7) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17131z8) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17131_9) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17132_1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17132_10) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17132_11) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17132_3) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17132_4) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17132_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17132_7) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17132_8) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17132_9) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17133) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17133z5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17134) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_17135) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17135z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17136) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17138z1) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17138z2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17138) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17138z3) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17138z4) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17138z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17138z6) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17138z7) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17138_8) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17139_2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17139_3) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_17139_5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17139_6) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17140) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17140z3) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17140z4) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17140_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17141_1) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_17141) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17141_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17142) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17142_5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_17143) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17144) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17144_5) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17144_8) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17145) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17146) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17147_7) rfl rfl,
    install (Registered.SectionDecisionsEnactExciseReimbursement.everyParagraph .readCA_17149_1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17149) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17149_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17151_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17151_2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17151) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17152) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17153_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17154) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17155) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17155_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17156_1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17156) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17156_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17156_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17157) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17157z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17158z1) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17158z2) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17158) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17158z3) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_17158_4) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17158_5) rfl rfl]
  aligned := rfl
noncomputable def caCompanyExcluded : Chapter where
  required := Required.caCompanyExcludedBody
  programs := [
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24301) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24302) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_24303) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24305) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24306) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24307) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z1) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z10) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z2) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z3) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z4) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z5y1994223) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z5y2022320) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z6) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z7) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z8) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24308z9) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24309z1) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24309) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24309z2) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24309z3) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24309z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24309z6) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24309z7) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24309z9) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24310) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24310z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24311) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24312) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24314) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24315) rfl rfl]
  aligned := rfl
noncomputable def caIncomeListed : Chapter where
  required := Required.caIncomeListedBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17081) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17082) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17083) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17085) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17085_7) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17086) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17087) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17087_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17087_6) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17088z1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17088) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17088z3) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_17090) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17091) rfl rfl]
  aligned := rfl
noncomputable def caCompanyListed : Chapter where
  required := Required.caCompanyListedBody
  programs := [
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24271) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .bonds24272) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24272_2) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24272z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24273) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax24273z5) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_24275) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_24276) rfl rfl]
  aligned := rfl
noncomputable def caRetire : Chapter where
  required := Required.caRetireBody
  programs := [
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17501) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17501_5) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17501_7) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17501_8) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17502) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17504) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_17506) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17507) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_17508) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17508_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .noFundingTaxCA17509) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17509_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_17510) rfl rfl]
  aligned := rfl
noncomputable def caAllocation : Chapter where
  required := Required.caAllocationBody
  programs := [
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_25101_1) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_25101_15) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25101) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25101z3) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_25102) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_25103) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_25104) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .california25105) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .unitary25106) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25106z5) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25107) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax25108) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25110) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25111z1) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25111) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25112) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25113) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25114) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_25116) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25120) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_25121) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_25122) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_25123) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25124) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25125) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_25126) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25127) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25128) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_25128_7) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25128z9) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_25129) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_25130) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_25131) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_25132) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25133) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_25134) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25135) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25136z1) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25136) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25137) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .compactCA25138) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .actNameCA25139) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25140) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax25141) rfl rfl]
  aligned := rfl
noncomputable def caSupplement : Chapter where
  required := Required.caSupplementBody
  programs := [
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75z1) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75z10) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75z11) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75z12) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_75_13) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_75_14) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75z15) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_18) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_75_20) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .suppClaim) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_75_22) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .extendedUseTest) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_3) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .explainSupplement) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_75_32) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_4) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75z40) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75z41) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_42) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .negativeClaim) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax75z5) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_50) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax75z51) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax75z52) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .defaultLawCA75_53) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax75z54) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax75z55) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_6) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax75z60) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax75z65) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .notReimbursableCA75_66) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_75_7) rfl rfl,
    install (Registered.CorporateEarningsManagingSupplementTaxes.everyParagraph .tax75z70) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_75_71) rfl rfl,
    install (Registered.SingleDecisionsRecordedLevyFrom2263_2.everyParagraph .accessoryChargesCA75_72) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_8) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_80) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_75_9) rfl rfl]
  aligned := rfl
noncomputable def caProducts : Chapter where
  required := Required.caProductsBody
  programs := [
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6351) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6352) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6353) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6354) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6355) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6356) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6356x5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6356x6) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6357x1) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6357) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6357x3) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6357x5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6357x7) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6358x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6358) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6358_2) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6358_4) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6358x5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6359_1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6359x2) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6359) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6359_3) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6359x4) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6359x45) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6359_7) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6359x8) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6360_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6360) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6361x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6361) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6361_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6362_3) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6362x4) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6362x5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6362x7) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6362x8) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6363x10) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6363) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6363_2) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6363x3) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6363x4) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6363x5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6363x6) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6363_7) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6363_8) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6363_9) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6364) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6364x5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6365) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6366x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6366x2) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6366) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6366x3) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6366x4) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6366_5) rfl rfl,
    install (Registered.SectionDecisionsEnactHistoricalLevies.everyParagraph .readCA_6367) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6368x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6368) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6368x2) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6368_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6368_7) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6368x9) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6369_1) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6369_2) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6369) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6369x4) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6369_5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6369x6) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6369x7) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6370) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6370x2) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6370x5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6371) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6372x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6372) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6373) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6374) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6375) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6375x5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6376x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6376) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6376x2) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6376_5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6377x1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6378) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6379) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6379_5) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6379x8) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6380) rfl rfl]
  aligned := rfl
noncomputable def caMeaning : Chapter where
  required := Required.caMeaningBody
  programs := [
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17001) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_17002) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17003) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17004) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17005) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17006) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17007) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .ventureFrame) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .pubFrame) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17009) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .personalPeriod) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17011) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17012) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .residentLeg) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_17015) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .partYearStatus) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17016) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17017) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17018) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17019) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17020_1) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17020_11) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .labor) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17020_13) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .convention) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17020) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17020_2) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17020_3) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17020_4) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17020_5) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .insuredParty) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17020_7) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17020_8) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17020_9) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17021) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17021_5) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .rdpTreatment) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17022) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17023) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17024) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .stateIncorporation) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17026) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_17028) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17029) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .preReform) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17030) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17031) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17032) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_17033) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .timingAct) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17035) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17036) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .relatedSources) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .priceSeries) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_17039_1) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17039_2) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17039) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17039z3) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17039z4) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17039z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax17039z6) rfl rfl]
  aligned := rfl
noncomputable def caCompanyMeaning : Chapter where
  required := Required.caCompanyMeaningBody
  programs := [
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23001) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23002) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23003) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23004) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_23030) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23031) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_23032) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23033) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_23034) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23035) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23036_1) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax23036z2) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax23036) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax23036z3) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax23036z4) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax23036z5) rfl rfl,
    install (Registered.CorporateEarningsRpiiCoverage.everyParagraph .tax23036z6) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23037) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23038) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23038z5) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23039) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23040z1) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23040) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23041) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23042) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23043_5) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23044) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23045_1) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23045_2) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23045) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23045_3) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23045_4) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23045_5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23045z6) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope23046) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23046z5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope23047) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23048) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_23049_1) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope23049) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_23049_2) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23050) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23051) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23051z5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23051z7) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_23052) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23053) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_23054) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_23055) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23056) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_23057) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23058) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_23059) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23060) rfl rfl]
  aligned := rfl
noncomputable def caPersonalMinimum : Chapter where
  required := Required.caPersonalMinimumBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17062_1) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec17062) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17062_3) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17062_5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17063) rfl rfl]
  aligned := rfl
noncomputable def caCompanyMinimum : Chapter where
  required := Required.caCompanyMinimumBody
  programs := [
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23400) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23453) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23455) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_23455_5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23456) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope23456_5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23457) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23459) rfl rfl]
  aligned := rfl
noncomputable def caHomeRelief : Chapter where
  required := Required.caHomeReliefBody
  programs := [
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .title20501) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .cross20502) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .claimant20503) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .claimant20504) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .claimant20505) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .claimant20506) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .claimant20507) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .boat20508) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .home20508) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .occupy20509) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .payment20510) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .family20511) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .accrued20512) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .partial20513) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .threshold20514) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .both20541) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .who20542) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .owners20543) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .tenants20544) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .offset20561) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .waiver20562) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .time20563) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .priority20564) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20581) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20582) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20583) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20584) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20585) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20586) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20601) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20602) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20603) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20605) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20621) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20622) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20625) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20626) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20627) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20628) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20629) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20630) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20630_5) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20632) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20634) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20635) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20636) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20637) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20638) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_1) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_10) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_11) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_12) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_13) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_2) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_4) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_5) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_6) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_7) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_8) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20639_9) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_1) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_10) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_11) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_12) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_2) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_3) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_4) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_5) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_6) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_7) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_8) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20640_9) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20641) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20641_5) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20642) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20643) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20644) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20644_5) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20645_1) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20645) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20645_5) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20645_6) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20645_7) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20645_9) rfl rfl,
    install (Registered.IncomeDeductionsUnifiedEstate.everyParagraph .post20646) rfl rfl]
  aligned := rfl
noncomputable def caFiling : Chapter where
  required := Required.caFilingBody
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[74]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[75]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[76]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[77]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[78]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[79]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[80]'(by decide +kernel))) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec18510) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[60]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[50]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[51]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[52]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[53]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[54]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[55]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[56]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[57]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[58]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[61]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[62]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[64]'(by decide +kernel))) rfl rfl,
    install (Registered.IncomeDeductionsYearsAndMethods.everyParagraph .sec18534) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[65]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[66]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[67]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[81]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[82]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[83]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[85]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[92]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[93]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[96]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[95]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[98]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def caIncomeDefinitions : Chapter where
  required := Required.caIncomeDefinitionsBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17071) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17072) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17073) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17073_5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17074) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope17075) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .floor17076) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17077) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax17078) rfl rfl]
  aligned := rfl
noncomputable def caPersonalDispositions : Chapter where
  required := Required.caPersonalDispositionsBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope18031) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec18031_5) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax18032) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec18036) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_18036_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_18037) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .no844CA18037_5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope18038) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .state18038) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec18039) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax18041z5) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec18042) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope18045) rfl rfl]
  aligned := rfl
noncomputable def caCorporateDispositions : Chapter where
  required := Required.caCorporateDispositionsBody
  programs := [
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24901) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24902) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24905) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .caDealerMarkCA24905_5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24911) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24912) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24913) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24914) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24915) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24916_2) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24916) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24917) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24918) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24919) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24941) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24941z5) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24942) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24943) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24944) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24945) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24946) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24947) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24948) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24949z1) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24949) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24949z2) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24949_3) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24949z5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24950) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .company844CA24950_5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24951) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24952) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24953) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24954_1) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24954) rfl rfl,
    install (Registered.CorporateEarningsReplacementInCalifornia.everyParagraph .tax24955) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24961) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24962) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24963) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24964) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24965) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24966_1) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24966) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24966_2) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .noPublicLaw126CA24990_1) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope24990) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24990_2) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24990z4) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24990z5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24990z6) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_24990_7) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24990_8) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24990_9) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24991) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax24993) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24995) rfl rfl,
    install (Registered.SectionDecisionsEnactConform.everyParagraph .readCA_24998) rfl rfl]
  aligned := rfl
noncomputable def caCapital : Chapter where
  required := Required.caCapitalBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope18151) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_18151_5) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_18151_9) rfl rfl,
    install (Registered.IncomeDeductions.everyParagraph .state18152) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_18154) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_18155) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_18155_5) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_18155_6) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax18165) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec18171) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec18171_5) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_18177) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec18178) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax18180) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_18181) rfl rfl]
  aligned := rfl
noncomputable def caSourcedDeductions : Chapter where
  required := Required.caSourcedDeductionsBody
  programs := [
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_17301) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17301_3) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_17301_4) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_17301_5) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17302) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_17304) rfl rfl,
    install (Registered.SectionDecisionsEnactShops.everyParagraph .readCA_17306) rfl rfl,
    install (Registered.IncomeDeductionsTransferEvents.everyParagraph .sec17307) rfl rfl]
  aligned := rfl
noncomputable def caSource : Chapter where
  required := Required.caSourceBody
  programs := [
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17951) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17952) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17952_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17953) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_17954) rfl rfl,
    install (Registered.IncomeDeductionsEstateInterest.everyParagraph .sec17955) rfl rfl]
  aligned := rfl
noncomputable def caOwnershipStatements : Chapter where
  required := Required.caOwnershipStatementsBody
  programs := [
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480x1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480x2) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480x3) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480x4) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480x5) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480x6) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480x7) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca480x8) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_481) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .successorCA482_1) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca482) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca483) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .inquiryCA484) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_485) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .insurerEvidenceCA487) rfl rfl]
  aligned := rfl
noncomputable def caOwnership : Chapter where
  required := Required.caOwnershipBody
  programs := [
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope60) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax61) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax62z1) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_62_11) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax62z2) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax62) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax62z3) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax62z5) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax63z1) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax63) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax63z2) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax64z1) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax64) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax65z1) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax65) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax66) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_67) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax68) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax69) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax69z3) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax69z4) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax69z5) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax69z6) rfl rfl]
  aligned := rfl
noncomputable def caBase : Chapter where
  required := Required.caBaseBody
  programs := [
    install (Registered.SectionDecisions.everyParagraph .readCA_50) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax51) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax51z5) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax52) rfl rfl,
    install (Registered.CorporateEarningsAmountsFromEmployerPlans.everyParagraph .tax53) rfl rfl]
  aligned := rfl
noncomputable def caSales : Chapter where
  required := Required.caSalesBody
  programs := [
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6051x1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6051x15) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6051) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6051x2) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6051_3) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6051x4) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6051x45) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6051x5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6051_6) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6051x8) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca6052) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca6054) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6055v20243410) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6055v2024349) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6066) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6066x3) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .localNumberCA6066_4) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .warnedCA6066_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6067) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .movedCA6068) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .againCA6069) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6070) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6070x5) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6071x1) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .illicitCA6071) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6072) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_6073_1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6073) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6073x2) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6074) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6075) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6077) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6091) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6092_1) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6092) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6092x5) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6093) rfl rfl,
    install (Registered.SingleDecisionsSpecificLevy.everyParagraph .byCA_6094_1) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6094) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6094x5) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6095) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6150) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6151) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6152) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6154) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6156) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_6158) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .inactiveSupportCA6160) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6162) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .retentionCA6164) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .inspectionCA6166) rfl rfl,
    install (Registered.SectionDecisionsEnactLegacyFromCA_16733.everyParagraph .readCA_6168) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6170) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6172) rfl rfl]
  aligned := rfl
noncomputable def caUse : Chapter where
  required := Required.caUseBody
  programs := [
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6201x1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6201x15) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6201) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6201x2) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6201_3) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6201x4) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6201x45) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6201x5) rfl rfl,
    install (Registered.StateProcedureSanDiegoJustice.everyParagraph .ca6201x55) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6201_6) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6201x7) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6201x8) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6202) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6202_5) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6202x7) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6203x1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6203v20113132) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6203v2019345) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6203v201954) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6203x5v20243411) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6203x5v20243412) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_6204) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .advertiseCA6205) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6206) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .criminalCA6207) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6225v20233551) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6225v20233552) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .registerCA6226) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6241) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6242) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6243x1) rfl rfl,
    install (Registered.SingleDecisionsExactPolicy.everyParagraph .scope6243) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6244) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6245) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6245x5) rfl rfl,
    install (Registered.SingleDecisionsRecordedCollection.everyParagraph .import1941CA6246) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6247) rfl rfl,
    install (Registered.StateProcedureVendorEventsAndFarmSales.everyParagraph .ca6248) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6249) rfl rfl]
  aligned := rfl
noncomputable def caAudit : Chapter where
  required := Required.caAuditBody
  programs := [
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7076x1) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7076x2) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7076v2003871) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7076x3) rfl rfl,
    install (Registered.StateProcedureHistoricalCountyAid.everyParagraph .ca7076x4) rfl rfl]
  aligned := rfl
noncomputable def caRedetermination : Chapter where
  required := Required.caRedeterminationBody
  programs := [
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca6561) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca6561x5) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca6562) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca6563) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca6564) rfl rfl,
    install (Registered.StateProcedurePetitionForReview.everyParagraph .ca6565) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6566) rfl rfl]
  aligned := rfl
noncomputable def caJeopardy : Chapter where
  required := Required.caJeopardyBody
  programs := [
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6536) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6537) rfl rfl,
    install (Registered.StateProcedureDealerAndFuelAdvances.everyParagraph .ca6538) rfl rfl,
    install (Registered.StateProcedureUrgentHearing.everyParagraph .ca6538x5) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6539) rfl rfl]
  aligned := rfl
noncomputable def caNonFiling : Chapter where
  required := Required.caNonFilingBody
  programs := [
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6511) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6512) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6513) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6514_1) rfl rfl,
    install (Registered.StateProcedureAssessedBalances.everyParagraph .ca6514) rfl rfl,
    install (Registered.StateProcedureAdvertisedAuction.everyParagraph .ca6515) rfl rfl]
  aligned := rfl
noncomputable def caLawsuit : Chapter where
  required := Required.caLawsuitBody
  programs := [
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6931) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6932) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6933) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6934) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6935) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6936) rfl rfl,
    install (Registered.SectionDecisionsEnactPreparers.everyParagraph .readCA_6937) rfl rfl]
  aligned := rfl
noncomputable def caRecovery : Chapter where
  required := Required.caRecoveryBody
  programs := [
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6961) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6962) rfl rfl,
    install (Registered.StateProcedureStateJudicialCollection.everyParagraph .ca6963) rfl rfl,
    install (Registered.StateProcedureRetailActRemedies.everyParagraph .ca6964) rfl rfl]
  aligned := rfl
noncomputable def caFranchise : Chapter where
  required := Required.caFranchiseBody
  programs := [
    install (Registered.CorporateEarnings.everyParagraph .nexus23101) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .purchasing231015) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .shares23102) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .convention23104) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .duration23113) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .dormant23114) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .start231511) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .leave231512) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .company23151) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .minimum23153) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .levy23154) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .posting23155) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .relief23156) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .bank23181) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .retained23182) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .start231831) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .leave231832) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .financing23183) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .rate23186) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .receipt23187) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .posting23188) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .own23201) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .transfers23202) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .evidence23203) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .time23204) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .union23221) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .first23222) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .short23222a) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .later23223) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .income23224) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .chapter232245) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .balance23225) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .deferred23226) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .borrowed23251) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .transferYear23253) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .restart23281) rfl rfl,
    install (Registered.CorporateEarningsShareholderDividends.everyParagraph .revivor23282) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23301) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23301_5) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23301_6) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23302) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_23303) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23304z1) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_23304_5) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23305z1) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23305) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23305_2) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23305z5) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23305a) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_23305b) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23305c) rfl rfl,
    install (Registered.SingleDecisionsRecordedProcedureFromUS7442.everyParagraph .defaultCertificateCA23305d) rfl rfl,
    install (Registered.CorporateEarningsNonprofitUseAndRecognition.everyParagraph .tax23305e) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23310) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23311) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .filed23331) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .final23332) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .finance233325) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .pending23333) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .help23335) rfl rfl,
    install (Registered.CorporateEarningsEnterpriseLossCarry.everyParagraph .tax23361) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23362) rfl rfl,
    install (Registered.SingleDecisionsSpecificCollection.everyParagraph .byCA_23363) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_23364) rfl rfl,
    install (Registered.SectionDecisions.everyParagraph .readCA_23364a) rfl rfl]
  aligned := rfl
noncomputable def caCompanyEstimates : Chapter where
  required := Required.caCompanyEstimatesBody
  programs := [
    install (Registered.CorporateEarnings.everyParagraph .bank19021) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .amount19023) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .dates19025) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .revise19026) rfl rfl,
    install (Registered.CorporateEarnings.everyParagraph .initial19027) rfl rfl]
  aligned := rfl
noncomputable def caVehicles : Chapter where
  required := Required.caVehiclesBody
  programs := [
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6271) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_6272) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6273) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6274) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6275) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6276x1) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6277) rfl rfl,
    install (Registered.SectionDecisionsEnactTaxableYear.everyParagraph .readCA_6281) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6282) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6283) rfl rfl,
    install (Registered.SingleDecisionsSpecificOtherStateFromCA_6368_5.everyParagraph .byCA_6284) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6285) rfl rfl,
    install (Registered.SectionDecisionsEnactProceedings.everyParagraph .readCA_6291) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6292) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6293) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6294) rfl rfl,
    install (Registered.StateProcedureAdjustedRetailBases.everyParagraph .ca6295) rfl rfl]
  aligned := rfl
noncomputable def caRemaining0 : Chapter where
  required := Required.caRemaining0Body
  programs := [
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[17]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[18]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[20]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[19]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[21]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[22]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[23]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[24]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[25]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[26]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[27]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[0]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[42]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[41]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[28]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[29]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[30]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[8]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[9]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[10]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[11]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[31]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[12]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[1]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[13]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[14]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[36]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[37]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[38]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[39]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[15]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[40]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[49]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[46]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[47]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[48]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[45]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[2]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[43]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[44]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[3]'(by decide +kernel))) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca568) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[4]'(by decide +kernel))) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .coverageCA601) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca602) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca606) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .entryCA607_5) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .splitCA607) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .sameAssesseeCA608) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .improvementLiabilityCA609) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca610) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .absentOwnerCA611) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .representativeCA612) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca613) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .entryDefaultCA614) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .indexToCollectorCA615) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca616) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .giveAuditorCA617) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .alternativeLayoutCA618) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca619x2) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca619) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca620) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca621) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .leaseCA623) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .officialInspectionCA646) rfl rfl,
    install (Registered.StateProcedureCompletingLocalRoll.everyParagraph .ca647) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .unsecuredDescriptionCA648) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .copiesCA649) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca670) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca671) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca672) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .limitedAppraiserCA673) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca674) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca675) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca676) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .limitedAnalystCA677) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .interimAnalystCA678) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .canPrepareCA679) rfl rfl,
    install (Registered.SingleDecisions.everyParagraph .optInCA680) rfl rfl,
    install (Registered.StateProcedureStaffingAppeals.everyParagraph .ca681) rfl rfl]
  aligned := rfl
noncomputable def caRemaining80 : Chapter where
  required := Required.caRemaining80Body
  programs := [
    install (Registered.StateProcedureInsolvencyPreference.everyParagraph .ca6981) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[5]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[6]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[16]'(by decide +kernel))) rfl rfl,
    install (Registered.everyOrderedParagraph (TaxLaw.CodeConstructionLaw.printedContracts[7]'(by decide +kernel))) rfl rfl]
  aligned := rfl
noncomputable def ca : List Chapter := [caLast30x1,
  caLast30x10x1,
  caLast30x11,
  caLast30x12,
  caLast30x2,
  caLast30x3,
  caLast30x4,
  caLast30x8,
  caLast30x9,
  caLast33,
  caLast34x1,
  caLast34x10x1,
  caLast34x11,
  caLast34x12,
  caLast34x2,
  caLast34x3,
  caLast34x4,
  caLast34x5,
  caLast34x6,
  caLast35,
  caLast36,
  caLast38x1,
  caLast38x10,
  caLast38x2,
  caLast38x3,
  caLast38x4,
  caLast38x8,
  caLast38x9,
  caLast39x1,
  caLast39x2,
  caLast39x3,
  caLast39x7x1,
  caLast39x7x2,
  caLast39x7x3,
  caLast39x7x4,
  caLast40x1,
  caLast40x2,
  caLast40x3,
  caLast40x7x1,
  caLast40x7x2,
  caLast40x7x3,
  caLast40x7x4,
  caLast40x7x5,
  caLast41,
  caLast42x1,
  caLast42x2,
  caLast42x6x1,
  caLast42x7,
  caLast42x8,
  caLast42x9,
  caLast43,
  caLast44,
  caLast45x1,
  caLast45x2,
  caLast45x6x1,
  caLast45x7,
  caLast45x8,
  caLast45x9,
  caLast46x1,
  caLast46x2,
  caLast46x6x1,
  caLast46x7,
  caLast46x8,
  caLast46x9,
  caLast47,
  caLast48x1,
  caLast48x2,
  caLast48x6x1,
  caLast48x7,
  caLast48x8,
  caLast49,
  caLast50x1,
  caLast50x2,
  caLast50x6x1,
  caLast50x7,
  caLast50x8,
  caTaxNoticep6,
  caTaxNoticep7,
  caTaxNoticep14,
  caTaxNoticep30,
  caTaxNoticep34,
  caTaxNoticep38,
  caTaxNoticep39,
  caTaxNoticep40,
  caTaxNoticep42,
  caTaxNoticep45,
  caTaxNoticep46,
  caTaxNoticep48,
  caTaxNoticep50,
  caTaxNoticep51,
  caFuelPart6x1,
  caFuelPart6x10,
  caFuelPart6x11,
  caFuelPart6x12,
  caFuelPart6x13,
  caFuelPart6x2,
  caFuelPart6x3,
  caFuelPart6x4,
  caFuelPart6x5,
  caFuelPart6x9x1,
  caFuelPart7x1,
  caFuelPart7x10,
  caFuelPart7x11,
  caFuelPart7x2,
  caFuelPart7x3,
  caFuelPart7x4,
  caFuelPart7x5,
  caFuelPart7x9x1,
  caFuelPart8,
  caFuelPart9,
  caFuelPart51x1,
  caFuelPart51x10x1,
  caFuelPart51x11,
  caFuelPart51x12,
  caFuelPart51x2,
  caFuelPart51x3,
  caFuelPart51x4,
  caFuelPart51x5,
  caFuelPart51x6,
  caVLFEntire,
  caRailcarsx1,
  caRailcarsx2,
  caRailcarsx3,
  caRailcarsx7,
  caRailcarsx8,
  caLocalVlf,
  caLocalTransit,
  caVehicleAssess,
  caRealTransfer,
  caCountyDefers,
  caRemedyMotor,
  caRemedyUseFuel,
  caRemedyCT,
  caRemedyAlc,
  caRemedyPower,
  caRemedyPhone,
  caRemedyHazard,
  caRemedyWaste,
  caRemedyOil,
  caRemedyTank,
  caRemedyFee,
  caRemedyDiesel,
  caCollectExcisep6,
  caCollectExcisep7,
  caCollectExcisep14,
  caCollectExcisep30,
  caCollectExcisep34,
  caCollectExcisep38,
  caCollectExcisep39,
  caCollectExcisep40,
  caCollectExcisep42,
  caCollectExcisep45,
  caCollectExcisep46,
  caCollectExcisep48,
  caCollectExcisep50,
  caCollectExcisep51,
  caRefundExcisep6,
  caRefundExcisep7,
  caRefundExcisep14,
  caRefundExcisep30,
  caRefundExcisep34,
  caRefundExcisep38,
  caRefundExcisep39,
  caRefundExcisep40,
  caRefundExcisep42,
  caRefundExcisep45,
  caRefundExcisep46,
  caRefundExcisep48,
  caRefundExcisep50,
  caRefundExcisep51,
  caPropertyCorrections,
  caLevyLien,
  caAircraft,
  caRacehorse,
  caManufactured,
  caAdvocate,
  caPayTax,
  caRedemption,
  caDefaultSale,
  caPropertyFunds,
  caSaleCertificates,
  caOpenAcres,
  caTPZ,
  caMills,
  caLocalValue,
  caAssetsByPlace,
  caStateAssets,
  caEqualize,
  caDistrictShare,
  caLandExemptions,
  caLandMap,
  caLandTools,
  caLandPropertyReturns,
  caLandPenaltyProperty,
  caLandEscaped,
  caLandInventoryAssessment,
  caLandOfficerBonds,
  caElectronicSales,
  caQuarteredLevy,
  caDisclosureRecords,
  caVoluntaryGifts,
  caConstruction,
  caPenal,
  caAdministration,
  caBoardAdmin,
  caTaxForms,
  caSpecialFees,
  caIncomeFunds,
  caSpecialTransactions,
  caCaseYears,
  caRefundRights,
  caCollectionSuits,
  caRefundActions,
  caCancelTaxes,
  caEarnings,
  caAgreements,
  caProtests,
  caDerivative,
  caUrgent,
  caTaxInterest,
  caDisclosure,
  caDelinquency,
  caRecoverChecks,
  caCollections,
  caITAdditions,
  caCompanyFiles,
  caFileForm,
  caInfoReports,
  caHealthMandate,
  caITPayment,
  caBradley,
  caDistricts,
  caPermit,
  caExtra,
  caParcelRule,
  caParcelReview,
  caParcelNotice,
  caParcelLevy,
  caParcelShare,
  caShopRoles,
  caShopStreamlined,
  caShopFacilitated,
  caShopEmissions,
  caShopSellerExemptions,
  caShopUseExemptions,
  caShopApprovals,
  caShopPeriod,
  caShopAdvance,
  caShopBanking,
  caShopSupplier,
  caShopService,
  caShopAddition,
  caShopRecovery,
  caShopOverpaid,
  caShopAgency,
  caShopList,
  caShopAmnesty,
  caShopRights,
  caShopRevenue,
  caShopOffense,
  caShopPreclusion,
  caITRights,
  caITAmnesty,
  caITClose,
  caDeath,
  caSkip,
  caWages,
  caInsurer,
  caDirectInsurance,
  caPlanExempt,
  caCommonDisclosure,
  caExemptEntity,
  caAssetPools,
  caPersonalIncentives,
  caFirmIncentives,
  caTiming,
  caResources,
  caFirmTiming,
  caFirmResources,
  caTrustees,
  caPartner,
  caUnrelatedTrust,
  caSmallFirm,
  caIncomeCompanies,
  caTwoRates,
  caDeferredPay,
  caStock,
  caCorpStock,
  caOtherState,
  caLP,
  caLLC,
  caLLP,
  caPTE,
  caNextPTE,
  caCorporateExclusions,
  caFirmExtra,
  caFirmCannot,
  caItemized,
  caFirmCosts,
  caExcluded,
  caCompanyExcluded,
  caIncomeListed,
  caCompanyListed,
  caRetire,
  caAllocation,
  caSupplement,
  caProducts,
  caMeaning,
  caCompanyMeaning,
  caPersonalMinimum,
  caCompanyMinimum,
  caHomeRelief,
  caFiling,
  caIncomeDefinitions,
  caPersonalDispositions,
  caCorporateDispositions,
  caCapital,
  caSourcedDeductions,
  caSource,
  caOwnershipStatements,
  caOwnership,
  caBase,
  caSales,
  caUse,
  caAudit,
  caRedetermination,
  caJeopardy,
  caNonFiling,
  caLawsuit,
  caRecovery,
  caFranchise,
  caCompanyEstimates,
  caVehicles,
  caRemaining0,
  caRemaining80]
theorem caInventory : (programs ca).map Program.anchor = Required.caBody :=
  same_order ca
theorem caAt (i : Nat) (a : Anchor) :
    Required.caBody[i]? = some a ↔
    ∃ p, (programs ca)[i]? = some p ∧ p.anchor = a ∧ Guarantees p :=
  at_index ca i a
theorem both (a : Anchor) (h : a ∈ Required.usBody ++ Required.caBody) :
    ∃ p ∈ programs us ++ programs ca, p.anchor = a ∧ Guarantees p := by
  rw [← usInventory, ← caInventory, ← List.map_append, List.mem_map] at h
  obtain ⟨p, used, version⟩ := h
  exact ⟨p, used, version, program_correct p⟩
end BookChecks

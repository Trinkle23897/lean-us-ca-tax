import TaxLaw.BusinessCreditsTransactionSurtaxRules
namespace TaxLaw.BusinessCreditsTransactionSurtaxLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def transactionSurtaxCode : FederalServiceQuestion → Code
  | .tanningCharge .. => .tanningCharge
  | .procurementCharge .. => .procurementCharge
  | .drugNegotiation .. => .drugNegotiation

theorem transactionSurtax_every_paragraph (x : FederalServiceQuestion) :
    coveredRows (transactionSurtaxPlan x) (transactionSurtaxCode x).words ∧
    consequence ⟨transactionSurtaxCode x,some true,.transactionSurtax x⟩ = .effect (.transactionSurtax (decidePlan (transactionSurtaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assuredSalesCode : SupplyQuestion → Code
  | .saleRelief .. => .saleRelief
  | .saleRegistration .. => .saleRegistration
  | .saleResumption .. => .saleResumption

theorem assuredSales_every_paragraph (x : SupplyQuestion) :
    coveredRows (assuredSalesPlan x) (assuredSalesCode x).words ∧
    consequence ⟨assuredSalesCode x,some true,.assuredSales x⟩ = .effect (.assuredSales (decidePlan (assuredSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def makerTimingCode : ManufacturerPriceQuestion → Code
  | .priceUnderMaker .. => .priceUnderMaker
  | .leasedArticle .. => .leasedArticle
  | .selfMadeUse .. => .selfMadeUse

theorem makerTiming_every_paragraph (x : ManufacturerPriceQuestion) :
    coveredRows (makerTimingPlan x) (makerTimingCode x).words ∧
    consequence ⟨makerTimingCode x,some true,.makerTiming x⟩ = .effect (.makerTiming (decidePlan (makerTimingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def articleTaxCode : ManufacturedQuestion → Code
  | .coalDuty .. => .coalDuty
  | .doseDuty .. => .doseDuty
  | .doseDefined .. => .doseDefined
  | .sportDuty .. => .sportDuty
  | .anglingGoods .. => .anglingGoods
  | .armsExclusion .. => .armsExclusion

theorem articleTax_every_paragraph (x : ManufacturedQuestion) :
    coveredRows (articleTaxPlan x) (articleTaxCode x).words ∧
    consequence ⟨articleTaxCode x,some true,.articleTax x⟩ = .effect (.articleTax (decidePlan (articleTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def routeChargesCode : FuelConsumerQuestion → Code
  | .retailFuel .. => .retailFuel
  | .waterwayFuel .. => .waterwayFuel
  | .fractionalFuel .. => .fractionalFuel

theorem routeCharges_every_paragraph (x : FuelConsumerQuestion) :
    coveredRows (routeChargesPlan x) (routeChargesCode x).words ∧
    consequence ⟨routeChargesCode x,some true,.routeCharges x⟩ = .effect (.routeCharges (decidePlan (routeChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelLicenseCode : TraderFuelQuestion → Code
  | .mandatoryFuelNumber .. => .mandatoryFuelNumber
  | .officerFuelDuty .. => .officerFuelDuty
  | .benefitFuelReport .. => .benefitFuelReport
  | .exchangedFuel .. => .exchangedFuel

theorem fuelLicense_every_paragraph (x : TraderFuelQuestion) :
    coveredRows (fuelLicensePlan x) (fuelLicenseCode x).words ∧
    consequence ⟨fuelLicenseCode x,some true,.fuelLicense x⟩ = .effect (.fuelLicense (decidePlan (fuelLicensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def terminalFuelCode : RackQuestion → Code
  | .terminalImposition .. => .terminalImposition
  | .dieselRelief .. => .dieselRelief
  | .fuelClasses .. => .fuelClasses
  | .userRecovery .. => .userRecovery

theorem terminalFuel_every_paragraph (x : RackQuestion) :
    coveredRows (terminalFuelPlan x) (terminalFuelCode x).words ∧
    consequence ⟨terminalFuelCode x,some true,.terminalFuel x⟩ = .effect (.terminalFuel (decidePlan (terminalFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def petroleumFundCode : PetroleumQuestion → Code
  | .oilCharge .. => .oilCharge
  | .oilCredit .. => .oilCredit

theorem petroleumFund_every_paragraph (x : PetroleumQuestion) :
    coveredRows (petroleumFundPlan x) (petroleumFundCode x).words ∧
    consequence ⟨petroleumFundCode x,some true,.petroleumFund x⟩ = .effect (.petroleumFund (decidePlan (petroleumFundPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def superfundDutyCode : SuperfundQuestion → Code
  | .industrialLevy .. => .industrialLevy
  | .industrialUses .. => .industrialUses
  | .substanceLevy .. => .substanceLevy
  | .listedSubstance .. => .listedSubstance

theorem superfundDuty_every_paragraph (x : SuperfundQuestion) :
    coveredRows (superfundDutyPlan x) (superfundDutyCode x).words ∧
    consequence ⟨superfundDutyCode x,some true,.superfundDuty x⟩ = .effect (.superfundDuty (decidePlan (superfundDutyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ozoneExcisesCode : OzoneQuestion → Code
  | .ozoneSale .. => .ozoneSale
  | .ozoneRecovery .. => .ozoneRecovery

theorem ozoneExcises_every_paragraph (x : OzoneQuestion) :
    coveredRows (ozoneExcisesPlan x) (ozoneExcisesCode x).words ∧
    consequence ⟨ozoneExcisesCode x,some true,.ozoneExcises x⟩ = .effect (.ozoneExcises (decidePlan (ozoneExcisesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def beverageRatesCode : BeverageRatesQuestion → Code
  | .spiritTax .. => .spiritTax
  | .spiritScope .. => .spiritScope
  | .ingredientRate .. => .ingredientRate
  | .wineLevy .. => .wineLevy
  | .beerLevy .. => .beerLevy
  | .beerScope .. => .beerScope
  | .rateDenial .. => .rateDenial

theorem beverageRates_every_paragraph (x : BeverageRatesQuestion) :
    coveredRows (beverageRatesPlan x) (beverageRatesCode x).words ∧
    consequence ⟨beverageRatesCode x,some true,.beverageRates x⟩ = .effect (.beverageRates (decidePlan (beverageRatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def bondedSpiritsCode : BondedSpiritsQuestion → Code
  | .removalPurpose .. => .removalPurpose
  | .spiritLien .. => .spiritLien
  | .distillerPerson .. => .distillerPerson
  | .removalAssessment .. => .removalAssessment
  | .spiritShortage .. => .spiritShortage
  | .withdrawalClass .. => .withdrawalClass
  | .bondedReturn .. => .bondedReturn
  | .subsequentGauge .. => .subsequentGauge
  | .bulkSpiritImport .. => .bulkSpiritImport

theorem bondedSpirits_every_paragraph (x : BondedSpiritsQuestion) :
    coveredRows (bondedSpiritsPlan x) (bondedSpiritsCode x).words ∧
    consequence ⟨bondedSpiritsCode x,some true,.bondedSpirits x⟩ = .effect (.bondedSpirits (decidePlan (bondedSpiritsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def alcoholScheduleCode : AlcoholScheduleQuestion → Code
  | .alcoholMethod .. => .alcoholMethod
  | .periodicAlcoholTax .. => .periodicAlcoholTax

theorem alcoholSchedule_every_paragraph (x : AlcoholScheduleQuestion) :
    coveredRows (alcoholSchedulePlan x) (alcoholScheduleCode x).words ∧
    consequence ⟨alcoholScheduleCode x,some true,.alcoholSchedule x⟩ = .effect (.alcoholSchedule (decidePlan (alcoholSchedulePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def beverageRecoveryCode : BeverageRecoveryQuestion → Code
  | .taxExportReturns .. => .taxExportReturns
  | .beverageDisaster .. => .beverageDisaster
  | .diplomaticEntry .. => .diplomaticEntry
  | .flavorDeduction .. => .flavorDeduction
  | .leafDisaster .. => .leafDisaster

theorem beverageRecovery_every_paragraph (x : BeverageRecoveryQuestion) :
    coveredRows (beverageRecoveryPlan x) (beverageRecoveryCode x).words ∧
    consequence ⟨beverageRecoveryCode x,some true,.beverageRecovery x⟩ = .effect (.beverageRecovery (decidePlan (beverageRecoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cellarRecoveriesCode : CellarRecoveriesQuestion → Code
  | .productAllowance .. => .productAllowance
  | .taxpayerForWine .. => .taxpayerForWine
  | .returnedWine .. => .returnedWine
  | .breweryExemption .. => .breweryExemption
  | .beerCollection .. => .beerCollection
  | .beerRecoveries .. => .beerRecoveries
  | .cellarRemoval .. => .cellarRemoval
  | .lostInCellar .. => .lostInCellar
  | .cellarWineSpirit .. => .cellarWineSpirit
  | .beerTransfer .. => .beerTransfer

theorem cellarRecoveries_every_paragraph (x : CellarRecoveriesQuestion) :
    coveredRows (cellarRecoveriesPlan x) (cellarRecoveriesCode x).words ∧
    consequence ⟨cellarRecoveriesCode x,some true,.cellarRecoveries x⟩ = .effect (.cellarRecoveries (decidePlan (cellarRecoveriesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def plantLicenseCode : PlantLicenseQuestion → Code
  | .equipmentNotice .. => .equipmentNotice
  | .spiritEstablishment .. => .spiritEstablishment
  | .producerBond .. => .producerBond
  | .exportSecurity .. => .exportSecurity
  | .replaceSurety .. => .replaceSurety
  | .securityReferences .. => .securityReferences
  | .coveredSite .. => .coveredSite
  | .setupRegistration .. => .setupRegistration
  | .producerSign .. => .producerSign
  | .fuelOperatingPermit .. => .fuelOperatingPermit
  | .authorizedCellar .. => .authorizedCellar
  | .brewerBond .. => .brewerBond
  | .breweryPremises .. => .breweryPremises
  | .breweryCitations .. => .breweryCitations
  | .treasuryBonds .. => .treasuryBonds

theorem plantLicense_every_paragraph (x : PlantLicenseQuestion) :
    coveredRows (plantLicensePlan x) (plantLicenseCode x).words ∧
    consequence ⟨plantLicenseCode x,some true,.plantLicense x⟩ = .effect (.plantLicense (decidePlan (plantLicensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dealerRecordsCode : DealerRecordsQuestion → Code
  | .wholesaleBooks .. => .wholesaleBooks
  | .retailBooks .. => .retailBooks
  | .preserveRecords .. => .preserveRecords
  | .industrialPackage .. => .industrialPackage
  | .sourceRestriction .. => .sourceRestriction
  | .containerMark .. => .containerMark
  | .saleContainer .. => .saleContainer

theorem dealerRecords_every_paragraph (x : DealerRecordsQuestion) :
    coveredRows (dealerRecordsPlan x) (dealerRecordsCode x).words ∧
    consequence ⟨dealerRecordsCode x,some true,.dealerRecords x⟩ = .effect (.dealerRecords (decidePlan (dealerRecordsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def plantControlsCode : PlantControlsQuestion → Code
  | .regulatedOperation .. => .regulatedOperation
  | .officerAccess .. => .officerAccess
  | .officialMeasurement .. => .officialMeasurement
  | .spiritRecords .. => .spiritRecords
  | .productionEntry .. => .productionEntry
  | .operatingNotice .. => .operatingNotice
  | .materialAuthority .. => .materialAuthority
  | .industrialReferences .. => .industrialReferences
  | .cellarIdentification .. => .cellarIdentification
  | .breweryRecords .. => .breweryRecords
  | .assignedRevenue .. => .assignedRevenue
  | .chapterRecords .. => .chapterRecords
  | .revenueProsecution .. => .revenueProsecution

theorem plantControls_every_paragraph (x : PlantControlsQuestion) :
    coveredRows (plantControlsPlan x) (plantControlsCode x).words ∧
    consequence ⟨plantControlsCode x,some true,.plantControls x⟩ = .effect (.plantControls (decidePlan (plantControlsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def industrialExciseCode : IndustrialExciseQuestion → Code
  | .userLicensing .. => .userLicensing
  | .useSecurity .. => .useSecurity
  | .authorizedArticles .. => .authorizedArticles
  | .dispositionReports .. => .dispositionReports
  | .institutionExperiment .. => .institutionExperiment
  | .territoryAlcohol .. => .territoryAlcohol
  | .vinegarRegistration .. => .vinegarRegistration
  | .vinegarOperation .. => .vinegarOperation
  | .vinegarTax .. => .vinegarTax
  | .fruitException .. => .fruitException

theorem industrialExcise_every_paragraph (x : IndustrialExciseQuestion) :
    coveredRows (industrialExcisePlan x) (industrialExciseCode x).words ∧
    consequence ⟨industrialExciseCode x,some true,.industrialExcise x⟩ = .effect (.industrialExcise (decidePlan (industrialExcisePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .tanningCharge => interpretationOf library transactionSurtaxCode transactionSurtaxPlan
      .transactionSurtax .transactionSurtax transactionSurtax_every_paragraph (.tanningCharge uvBill)
  | .procurementCharge => interpretationOf library transactionSurtaxCode transactionSurtaxPlan
      .transactionSurtax .transactionSurtax transactionSurtax_every_paragraph (.procurementCharge goodsBill)
  | .drugNegotiation => interpretationOf library transactionSurtaxCode transactionSurtaxPlan
      .transactionSurtax .transactionSurtax transactionSurtax_every_paragraph (.drugNegotiation negotiationBill)
  | .saleRelief => interpretationOf library assuredSalesCode assuredSalesPlan
      .assuredSales .assuredSales assuredSales_every_paragraph (.saleRelief exportedSupply)
  | .saleRegistration => interpretationOf library assuredSalesCode assuredSalesPlan
      .assuredSales .assuredSales assuredSales_every_paragraph (.saleRegistration exportedSupply)
  | .saleResumption => interpretationOf library assuredSalesCode assuredSalesPlan
      .assuredSales .assuredSales assuredSales_every_paragraph (.saleResumption exportedSupply)
  | .priceUnderMaker => interpretationOf library makerTimingCode makerTimingPlan
      .makerTiming .makerTiming makerTiming_every_paragraph (.priceUnderMaker invoice4216)
  | .leasedArticle => interpretationOf library makerTimingCode makerTimingPlan
      .makerTiming .makerTiming makerTiming_every_paragraph (.leasedArticle lease4217)
  | .selfMadeUse => interpretationOf library makerTimingCode makerTimingPlan
      .makerTiming .makerTiming makerTiming_every_paragraph (.selfMadeUse use4218)
  | .coalDuty => interpretationOf library articleTaxCode articleTaxPlan
      .articleTax .articleTax articleTax_every_paragraph (.coalDuty mineLotTax)
  | .doseDuty => interpretationOf library articleTaxCode articleTaxPlan
      .articleTax .articleTax articleTax_every_paragraph (.doseDuty tripleDose)
  | .doseDefined => interpretationOf library articleTaxCode articleTaxPlan
      .articleTax .articleTax articleTax_every_paragraph (.doseDefined tripleDose)
  | .sportDuty => interpretationOf library articleTaxCode articleTaxPlan
      .articleTax .articleTax articleTax_every_paragraph (.sportDuty sportLot)
  | .anglingGoods => interpretationOf library articleTaxCode articleTaxPlan
      .articleTax .articleTax articleTax_every_paragraph (.anglingGoods sportLot)
  | .armsExclusion => interpretationOf library articleTaxCode articleTaxPlan
      .articleTax .articleTax articleTax_every_paragraph (.armsExclusion classFifty)
  | .retailFuel => interpretationOf library routeChargesCode routeChargesPlan
      .routeCharges .routeCharges routeCharges_every_paragraph (.retailFuel truckTax)
  | .waterwayFuel => interpretationOf library routeChargesCode routeChargesPlan
      .routeCharges .routeCharges routeCharges_every_paragraph (.waterwayFuel inlandTax)
  | .fractionalFuel => interpretationOf library routeChargesCode routeChargesPlan
      .routeCharges .routeCharges routeCharges_every_paragraph (.fractionalFuel fractionalFlightTax)
  | .mandatoryFuelNumber => interpretationOf library fuelLicenseCode fuelLicensePlan
      .fuelLicense .fuelLicense fuelLicense_every_paragraph (.mandatoryFuelNumber licensedRack)
  | .officerFuelDuty => interpretationOf library fuelLicenseCode fuelLicensePlan
      .fuelLicense .fuelLicense fuelLicense_every_paragraph (.officerFuelDuty licensedRack)
  | .benefitFuelReport => interpretationOf library fuelLicenseCode fuelLicensePlan
      .fuelLicense .fuelLicense fuelLicense_every_paragraph (.benefitFuelReport licensedRack)
  | .exchangedFuel => interpretationOf library fuelLicenseCode fuelLicensePlan
      .fuelLicense .fuelLicense fuelLicense_every_paragraph (.exchangedFuel licensedRack)
  | .terminalImposition => interpretationOf library terminalFuelCode terminalFuelPlan
      .terminalFuel .terminalFuel terminalFuel_every_paragraph (.terminalImposition rackUseSchool)
  | .dieselRelief => interpretationOf library terminalFuelCode terminalFuelPlan
      .terminalFuel .terminalFuel terminalFuel_every_paragraph (.dieselRelief dyedRack)
  | .fuelClasses => interpretationOf library terminalFuelCode terminalFuelPlan
      .terminalFuel .terminalFuel terminalFuel_every_paragraph (.fuelClasses rackUseSchool)
  | .userRecovery => interpretationOf library terminalFuelCode terminalFuelPlan
      .terminalFuel .terminalFuel terminalFuel_every_paragraph (.userRecovery rackUseSchool)
  | .oilCharge => interpretationOf library petroleumFundCode petroleumFundPlan
      .petroleumFund .petroleumFund petroleumFund_every_paragraph (.oilCharge oilWithReturn)
  | .oilCredit => interpretationOf library petroleumFundCode petroleumFundPlan
      .petroleumFund .petroleumFund petroleumFund_every_paragraph (.oilCredit oilWithReturn)
  | .industrialLevy => interpretationOf library superfundDutyCode superfundDutyPlan
      .superfundDuty .superfundDuty superfundDuty_every_paragraph (.industrialLevy metalShipment)
  | .industrialUses => interpretationOf library superfundDutyCode superfundDutyPlan
      .superfundDuty .superfundDuty superfundDuty_every_paragraph (.industrialUses metalShipment)
  | .substanceLevy => interpretationOf library superfundDutyCode superfundDutyPlan
      .superfundDuty .superfundDuty superfundDuty_every_paragraph (.substanceLevy metalShipment)
  | .listedSubstance => interpretationOf library superfundDutyCode superfundDutyPlan
      .superfundDuty .superfundDuty superfundDuty_every_paragraph (.listedSubstance metalShipment)
  | .ozoneSale => interpretationOf library ozoneExcisesCode ozoneExcisesPlan
      .ozoneExcises .ozoneExcises ozoneExcises_every_paragraph (.ozoneSale odcExport)
  | .ozoneRecovery => interpretationOf library ozoneExcisesCode ozoneExcisesPlan
      .ozoneExcises .ozoneExcises ozoneExcises_every_paragraph (.ozoneRecovery odcInventory)
  | .spiritTax => interpretationOf library beverageRatesCode beverageRatesPlan
      .beverageRates .beverageRates beverageRates_every_paragraph (.spiritTax borderSpirits)
  | .spiritScope => interpretationOf library beverageRatesCode beverageRatesPlan
      .beverageRates .beverageRates beverageRates_every_paragraph (.spiritScope borderSpirits)
  | .ingredientRate => interpretationOf library beverageRatesCode beverageRatesPlan
      .beverageRates .beverageRates beverageRates_every_paragraph (.ingredientRate borderSpirits)
  | .wineLevy => interpretationOf library beverageRatesCode beverageRatesPlan
      .beverageRates .beverageRates beverageRates_every_paragraph (.wineLevy orchardTax)
  | .beerLevy => interpretationOf library beverageRatesCode beverageRatesPlan
      .beverageRates .beverageRates beverageRates_every_paragraph (.beerLevy brewDuty)
  | .beerScope => interpretationOf library beverageRatesCode beverageRatesPlan
      .beverageRates .beverageRates beverageRates_every_paragraph (.beerScope brewDuty)
  | .rateDenial => interpretationOf library beverageRatesCode beverageRatesPlan
      .beverageRates .beverageRates beverageRates_every_paragraph (.rateDenial borderSpirits)
  | .removalPurpose => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.removalPurpose plantTransfer)
  | .spiritLien => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.spiritLien plantTransfer)
  | .distillerPerson => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.distillerPerson plantTransfer)
  | .removalAssessment => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.removalAssessment plantTransfer)
  | .spiritShortage => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.spiritShortage plantTransfer)
  | .withdrawalClass => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.withdrawalClass plantTransfer)
  | .bondedReturn => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.bondedReturn plantTransfer)
  | .subsequentGauge => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.subsequentGauge plantTransfer)
  | .bulkSpiritImport => interpretationOf library bondedSpiritsCode bondedSpiritsPlan
      .bondedSpirits .bondedSpirits bondedSpirits_every_paragraph (.bulkSpiritImport plantTransfer)
  | .alcoholMethod => interpretationOf library alcoholScheduleCode alcoholSchedulePlan
      .alcoholSchedule .alcoholSchedule alcoholSchedule_every_paragraph (.alcoholMethod periodCrossing)
  | .periodicAlcoholTax => interpretationOf library alcoholScheduleCode alcoholSchedulePlan
      .alcoholSchedule .alcoholSchedule alcoholSchedule_every_paragraph (.periodicAlcoholTax periodCrossing)
  | .taxExportReturns => interpretationOf library beverageRecoveryCode beverageRecoveryPlan
      .beverageRecovery .beverageRecovery beverageRecovery_every_paragraph (.taxExportReturns embassyUse)
  | .beverageDisaster => interpretationOf library beverageRecoveryCode beverageRecoveryPlan
      .beverageRecovery .beverageRecovery beverageRecovery_every_paragraph (.beverageDisaster (TaxLaw.DrinkTaxes.floods false true 24900))
  | .diplomaticEntry => interpretationOf library beverageRecoveryCode beverageRecoveryPlan
      .beverageRecovery .beverageRecovery beverageRecovery_every_paragraph (.diplomaticEntry embassyUse)
  | .flavorDeduction => interpretationOf library beverageRecoveryCode beverageRecoveryPlan
      .beverageRecovery .beverageRecovery beverageRecovery_every_paragraph (.flavorDeduction (TaxLaw.DrinkTaxes.soldTo .food 1))
  | .leafDisaster => interpretationOf library beverageRecoveryCode beverageRecoveryPlan
      .beverageRecovery .beverageRecovery beverageRecovery_every_paragraph (.leafDisaster (TaxLaw.DrinkTaxes.floods true true 24900))
  | .productAllowance => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.productAllowance storedWine)
  | .taxpayerForWine => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.taxpayerForWine storedWine)
  | .returnedWine => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.returnedWine storedWine)
  | .breweryExemption => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.breweryExemption oneAdultBeer)
  | .beerCollection => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.beerCollection oneAdultBeer)
  | .beerRecoveries => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.beerRecoveries oneAdultBeer)
  | .cellarRemoval => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.cellarRemoval storedWine)
  | .lostInCellar => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.lostInCellar storedWine)
  | .cellarWineSpirit => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.cellarWineSpirit storedWine)
  | .beerTransfer => interpretationOf library cellarRecoveriesCode cellarRecoveriesPlan
      .cellarRecoveries .cellarRecoveries cellarRecoveries_every_paragraph (.beerTransfer oneAdultBeer)
  | .equipmentNotice => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.equipmentNotice usSecurity)
  | .spiritEstablishment => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.spiritEstablishment usSecurity)
  | .producerBond => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.producerBond usSecurity)
  | .exportSecurity => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.exportSecurity usSecurity)
  | .replaceSurety => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.replaceSurety usSecurity)
  | .securityReferences => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.securityReferences usSecurity)
  | .coveredSite => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.coveredSite usSecurity)
  | .setupRegistration => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.setupRegistration usSecurity)
  | .producerSign => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.producerSign usSecurity)
  | .fuelOperatingPermit => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.fuelOperatingPermit fuelSecurity)
  | .authorizedCellar => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.authorizedCellar cellarSecurity)
  | .brewerBond => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.brewerBond brewSecurity)
  | .breweryPremises => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.breweryPremises brewSecurity)
  | .breweryCitations => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.breweryCitations brewSecurity)
  | .treasuryBonds => interpretationOf library plantLicenseCode plantLicensePlan
      .plantLicense .plantLicense plantLicense_every_paragraph (.treasuryBonds usSecurity)
  | .wholesaleBooks => interpretationOf library dealerRecordsCode dealerRecordsPlan
      .dealerRecords .dealerRecords dealerRecords_every_paragraph (.wholesaleBooks volumeDealer)
  | .retailBooks => interpretationOf library dealerRecordsCode dealerRecordsPlan
      .dealerRecords .dealerRecords dealerRecords_every_paragraph (.retailBooks volumeDealer)
  | .preserveRecords => interpretationOf library dealerRecordsCode dealerRecordsPlan
      .dealerRecords .dealerRecords dealerRecords_every_paragraph (.preserveRecords volumeDealer)
  | .industrialPackage => interpretationOf library dealerRecordsCode dealerRecordsPlan
      .dealerRecords .dealerRecords dealerRecords_every_paragraph (.industrialPackage volumeDealer)
  | .sourceRestriction => interpretationOf library dealerRecordsCode dealerRecordsPlan
      .dealerRecords .dealerRecords dealerRecords_every_paragraph (.sourceRestriction volumeDealer)
  | .containerMark => interpretationOf library dealerRecordsCode dealerRecordsPlan
      .dealerRecords .dealerRecords dealerRecords_every_paragraph (.containerMark volumeDealer)
  | .saleContainer => interpretationOf library dealerRecordsCode dealerRecordsPlan
      .dealerRecords .dealerRecords dealerRecords_every_paragraph (.saleContainer volumeDealer)
  | .regulatedOperation => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.regulatedOperation nightInspection)
  | .officerAccess => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.officerAccess nightInspection)
  | .officialMeasurement => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.officialMeasurement nightInspection)
  | .spiritRecords => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.spiritRecords nightInspection)
  | .productionEntry => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.productionEntry nightInspection)
  | .operatingNotice => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.operatingNotice nightInspection)
  | .materialAuthority => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.materialAuthority nightInspection)
  | .industrialReferences => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.industrialReferences nightInspection)
  | .cellarIdentification => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.cellarIdentification nightInspection)
  | .breweryRecords => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.breweryRecords nightInspection)
  | .assignedRevenue => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.assignedRevenue nightInspection)
  | .chapterRecords => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.chapterRecords nightInspection)
  | .revenueProsecution => interpretationOf library plantControlsCode plantControlsPlan
      .plantControls .plantControls plantControls_every_paragraph (.revenueProsecution nightInspection)
  | .userLicensing => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.userLicensing facilityPermit)
  | .useSecurity => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.useSecurity facilityPermit)
  | .authorizedArticles => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.authorizedArticles facilityPermit)
  | .dispositionReports => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.dispositionReports facilityPermit)
  | .institutionExperiment => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.institutionExperiment facilityPermit)
  | .territoryAlcohol => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.territoryAlcohol facilityPermit)
  | .vinegarRegistration => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.vinegarRegistration facilityPermit)
  | .vinegarOperation => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.vinegarOperation facilityPermit)
  | .vinegarTax => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.vinegarTax facilityPermit)
  | .fruitException => interpretationOf library industrialExciseCode industrialExcisePlan
      .industrialExcise .industrialExcise industrialExcise_every_paragraph (.fruitException facilityPermit)

def catalog : List Code := [
  .tanningCharge, .procurementCharge, .drugNegotiation, .saleRelief, .saleRegistration,
  .saleResumption, .priceUnderMaker, .leasedArticle, .selfMadeUse, .coalDuty,
  .doseDuty, .doseDefined, .sportDuty, .anglingGoods, .armsExclusion,
  .retailFuel, .waterwayFuel, .fractionalFuel, .mandatoryFuelNumber, .officerFuelDuty,
  .benefitFuelReport, .exchangedFuel, .terminalImposition, .dieselRelief, .fuelClasses,
  .userRecovery, .oilCharge, .oilCredit, .industrialLevy, .industrialUses,
  .substanceLevy, .listedSubstance, .ozoneSale, .ozoneRecovery, .spiritTax,
  .spiritScope, .ingredientRate, .wineLevy, .beerLevy, .beerScope,
  .rateDenial, .removalPurpose, .spiritLien, .distillerPerson, .removalAssessment,
  .spiritShortage, .withdrawalClass, .bondedReturn, .subsequentGauge, .bulkSpiritImport,
  .alcoholMethod, .periodicAlcoholTax, .taxExportReturns, .beverageDisaster, .diplomaticEntry,
  .flavorDeduction, .leafDisaster, .productAllowance, .taxpayerForWine, .returnedWine,
  .breweryExemption, .beerCollection, .beerRecoveries, .cellarRemoval, .lostInCellar,
  .cellarWineSpirit, .beerTransfer, .equipmentNotice, .spiritEstablishment, .producerBond,
  .exportSecurity, .replaceSurety, .securityReferences, .coveredSite, .setupRegistration,
  .producerSign, .fuelOperatingPermit, .authorizedCellar, .brewerBond, .breweryPremises,
  .breweryCitations, .treasuryBonds, .wholesaleBooks, .retailBooks, .preserveRecords,
  .industrialPackage, .sourceRestriction, .containerMark, .saleContainer, .regulatedOperation,
  .officerAccess, .officialMeasurement, .spiritRecords, .productionEntry, .operatingNotice,
  .materialAuthority, .industrialReferences, .cellarIdentification, .breweryRecords, .assignedRevenue,
  .chapterRecords, .revenueProsecution, .userLicensing, .useSecurity, .authorizedArticles,
  .dispositionReports, .institutionExperiment, .territoryAlcohol, .vinegarRegistration, .vinegarOperation,
  .vinegarTax, .fruitException]
end TaxLaw.BusinessCreditsTransactionSurtaxLaw

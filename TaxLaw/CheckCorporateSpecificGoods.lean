import TaxLaw.CheckCorporateRelief

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

structure CommemorativeGold where
  commemorativeCaliforniaGoldMedallion : Bool
  producedUnderGov7551 : Bool
  soldUnderGov7551 : Bool
  deriving Repr, ToJson, FromJson

def CommemorativeGold.eligible (x : CommemorativeGold) :=
  x.producedUnderGov7551 && x.soldUnderGov7551 && x.commemorativeCaliforniaGoldMedallion

def CommemorativeGold.Criteria (x : CommemorativeGold) :=
  x.commemorativeCaliforniaGoldMedallion ∧ x.soldUnderGov7551 ∧ x.producedUnderGov7551

theorem CommemorativeGold.qualified (x : CommemorativeGold) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def commemorativeGold := relief CommemorativeGold.qualified .exemptBoth ⟨true,true,true⟩

structure SoldByBuilder where
  vessel : Bool
  soldByItsBuilder : Bool
  tonsBurden : Nat
  unitsPerTon : Nat
  deriving Repr, ToJson, FromJson

def SoldByBuilder.eligible (x : SoldByBuilder) :=
  x.vessel && x.soldByItsBuilder && x.unitsPerTon > 0 && x.tonsBurden > 1000*x.unitsPerTon

def SoldByBuilder.Criteria (x : SoldByBuilder) :=
  x.soldByItsBuilder ∧ x.vessel ∧ x.unitsPerTon ≠ 0 ∧ x.tonsBurden ≥ 1 + x.unitsPerTon*1000

theorem SoldByBuilder.qualified (x : SoldByBuilder) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def soldByBuilder := relief SoldByBuilder.qualified .exemptSale ⟨true,true,10001,10⟩

structure AviationFuel where
  motorVehicleFuel : Bool
  usedToPropelAircraft : Bool
  aircraftJetFuel : Bool
  distributionTaxedUnderPartTwo : Bool
  subjectToRefund : Bool
  deriving Repr, ToJson, FromJson

def AviationFuel.eligible (x : AviationFuel) :=
  x.motorVehicleFuel && x.usedToPropelAircraft && !x.aircraftJetFuel &&
    x.distributionTaxedUnderPartTwo && !x.subjectToRefund

def AviationFuel.Criteria (x : AviationFuel) :=
  x.usedToPropelAircraft ∧ x.distributionTaxedUnderPartTwo ∧ x.motorVehicleFuel ∧
    ¬(x.subjectToRefund ∨ x.aircraftJetFuel)

theorem AviationFuel.qualified (x : AviationFuel) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def aviationFuel := relief AviationFuel.qualified .exemptBoth ⟨true,true,false,true,false⟩

structure PoultryProducts where
  usedForLitterInPoultryAndEggProduction : Bool
  finallyResoldAsFertilizer : Bool
  finallyIncorporatedInFertilizer : Bool
  deriving Repr, ToJson, FromJson

def PoultryProducts.eligible (x : PoultryProducts) :=
  x.usedForLitterInPoultryAndEggProduction && (x.finallyResoldAsFertilizer || x.finallyIncorporatedInFertilizer)

def PoultryProducts.Criteria (x : PoultryProducts) :=
  (x.finallyIncorporatedInFertilizer ∨ x.finallyResoldAsFertilizer) ∧ x.usedForLitterInPoultryAndEggProduction

theorem PoultryProducts.qualified (x : PoultryProducts) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def poultryProducts := relief PoultryProducts.qualified .exemptBoth ⟨true,false,true⟩

structure AnimalAdditive where
  drugOrMedicine : Bool
  primaryPurposeDiseasePreventionAndControl : Bool
  givenInFeedOrDrinkingWater : Bool
  foodAnimal : Bool
  animalForOrdinaryCourseSale : Bool
  deriving Repr, ToJson, FromJson

def AnimalAdditive.eligible (x : AnimalAdditive) :=
  x.drugOrMedicine && x.primaryPurposeDiseasePreventionAndControl &&
    x.givenInFeedOrDrinkingWater && (x.foodAnimal || x.animalForOrdinaryCourseSale)

def AnimalAdditive.Criteria (x : AnimalAdditive) :=
  (x.animalForOrdinaryCourseSale ∨ x.foodAnimal) ∧ x.givenInFeedOrDrinkingWater ∧
    x.drugOrMedicine ∧ x.primaryPurposeDiseasePreventionAndControl

theorem AnimalAdditive.qualified (x : AnimalAdditive) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def animalAdditive := relief AnimalAdditive.qualified .exemptBoth ⟨true,true,true,false,true⟩

structure Returnables where
  customarilyReturnedForReuse : Bool
  soldEmptyToFillerWhoSellsBoth : Bool
  soldTogetherWithContents : Bool
  contentsOutsideTaxMeasure : Bool
  retailContentsSale : Bool
  resoldForRefill : Bool
  soldOrLeasedEmptyForShipmentOfFoodForHumanConsumption : Bool
  foodWillBeSold : Bool
  deriving Repr, ToJson, FromJson

def Returnables.eligible (x : Returnables) :=
  (x.soldTogetherWithContents && (x.contentsOutsideTaxMeasure ||
      (x.customarilyReturnedForReuse && x.retailContentsSale))) ||
    (if x.customarilyReturnedForReuse then x.resoldForRefill else x.soldEmptyToFillerWhoSellsBoth) ||
    (x.foodWillBeSold && x.soldOrLeasedEmptyForShipmentOfFoodForHumanConsumption)

def Returnables.Criteria (x : Returnables) :=
  (¬x.customarilyReturnedForReuse ∧ x.soldEmptyToFillerWhoSellsBoth) ∨
    (x.contentsOutsideTaxMeasure ∧ x.soldTogetherWithContents) ∨
    (x.customarilyReturnedForReuse ∧ (x.resoldForRefill ∨
       (x.soldTogetherWithContents ∧ x.retailContentsSale))) ∨
    (x.soldOrLeasedEmptyForShipmentOfFoodForHumanConsumption ∧ x.foodWillBeSold)

theorem Returnables.qualified (x : Returnables) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def returnables := relief Returnables.qualified .exemptBoth ⟨true,false,false,false,false,true,false,false⟩

structure RailFreight where
  railFreightCar : Bool
  forInterstateCommerce : Bool
  forForeignCommerce : Bool
  deriving Repr, ToJson, FromJson

def RailFreight.eligible (x : RailFreight) :=
  x.railFreightCar && (x.forInterstateCommerce || x.forForeignCommerce)

def RailFreight.Criteria (x : RailFreight) :=
  (x.forForeignCommerce ∨ x.forInterstateCommerce) ∧ x.railFreightCar

theorem RailFreight.qualified (x : RailFreight) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def railFreight := relief RailFreight.qualified .exemptBoth ⟨true,true,false⟩

structure PassengerVehicle where
  passengerTransportationVehicle : Bool
  soldOrLeasedToCaltrans : Bool
  receivedTitleFromCaltransUnderGov14060 : Bool
  deriving Repr, ToJson, FromJson

def PassengerVehicle.eligible (x : PassengerVehicle) :=
  x.receivedTitleFromCaltransUnderGov14060 && x.passengerTransportationVehicle && x.soldOrLeasedToCaltrans

def PassengerVehicle.Criteria (x : PassengerVehicle) :=
  x.passengerTransportationVehicle ∧ x.soldOrLeasedToCaltrans ∧ x.receivedTitleFromCaltransUnderGov14060

theorem PassengerVehicle.qualified (x : PassengerVehicle) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def passengerVehicle := relief PassengerVehicle.qualified .exemptBoth ⟨true,true,true⟩

structure HistoricalOption where
  leaseOrSublease : California.Date
  optionExercisedAtTermEndBySamePerson : Bool
  claimant99203 : Bool
  eligibleForTransportationDevelopmentAllocations : Bool
  vehicleVesselOrRelatedEquipmentInPublicTransport : Bool
  claimantPaidSalesTaxReimbursementOrUseTaxOnAcquisition : Bool
  claimantSoldOrLeasedItAndLeasedItBack : Bool
  deriving Repr, ToJson, FromJson

def HistoricalOption.eligible (x : HistoricalOption) :=
  x.leaseOrSublease.valid && x.leaseOrSublease.stamp ≥ 20011101 && x.leaseOrSublease.stamp < 20090101 &&
    x.claimant99203 && x.eligibleForTransportationDevelopmentAllocations &&
    x.vehicleVesselOrRelatedEquipmentInPublicTransport && x.claimantPaidSalesTaxReimbursementOrUseTaxOnAcquisition &&
    x.claimantSoldOrLeasedItAndLeasedItBack && x.optionExercisedAtTermEndBySamePerson

def HistoricalOption.Criteria (x : HistoricalOption) :=
  x.optionExercisedAtTermEndBySamePerson ∧ x.claimantSoldOrLeasedItAndLeasedItBack ∧
    x.claimantPaidSalesTaxReimbursementOrUseTaxOnAcquisition ∧ x.vehicleVesselOrRelatedEquipmentInPublicTransport ∧
    x.claimant99203 ∧ x.eligibleForTransportationDevelopmentAllocations ∧ x.leaseOrSublease.valid ∧
    ((20011101 ≤ x.leaseOrSublease.stamp ∧ x.leaseOrSublease.stamp < 20040101) ∨
     (20040101 ≤ x.leaseOrSublease.stamp ∧ x.leaseOrSublease.stamp < 20090101))

theorem HistoricalOption.qualified (x : HistoricalOption) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def historicalOption := relief HistoricalOption.qualified .exemptBoth ⟨⟨2008,12,31⟩,true,true,true,true,true,true⟩

structure UsedDwellings where
  isUsed : Bool
  mobilehome18014 : Bool
  propertyTax5800 : Bool
  subsequentlyReinstatedAnnualLicense : Bool
  floatingHome229 : Bool
  taxedUnder229 : Bool
  deriving Repr, ToJson, FromJson

def UsedDwellings.eligible (x : UsedDwellings) :=
  x.isUsed && ((x.mobilehome18014 && x.propertyTax5800 && !x.subsequentlyReinstatedAnnualLicense) ||
    (x.floatingHome229 && x.taxedUnder229))

def UsedDwellings.Criteria (x : UsedDwellings) :=
  (x.mobilehome18014 ∧ x.isUsed ∧ x.propertyTax5800 ∧ ¬x.subsequentlyReinstatedAnnualLicense) ∨
    (x.taxedUnder229 ∧ x.isUsed ∧ x.floatingHome229)

theorem UsedDwellings.qualified (x : UsedDwellings) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def usedDwellings := relief UsedDwellings.qualified .exemptBoth ⟨true,true,true,false,false,false⟩

structure SpaceProperty where
  suborbitalOrbitalOrInterplanetarySpaceFlight : Bool
  intendedForLaunch : Bool
  flightCapablePropertyOrItsComponent : Bool
  toBePlacedOrUsedAboardSuchProperty : Bool
  fuelNotAdaptableToOrdinaryVehicles : Bool
  fuelProducedSoldAndUsedSolelyForSpaceFlight : Bool
  deriving Repr, ToJson, FromJson

def SpaceProperty.eligible (x : SpaceProperty) :=
  x.intendedForLaunch && x.suborbitalOrbitalOrInterplanetarySpaceFlight &&
    (x.flightCapablePropertyOrItsComponent || x.toBePlacedOrUsedAboardSuchProperty ||
      (x.fuelNotAdaptableToOrdinaryVehicles && x.fuelProducedSoldAndUsedSolelyForSpaceFlight))

def SpaceProperty.Criteria (x : SpaceProperty) :=
  (x.toBePlacedOrUsedAboardSuchProperty ∨ x.flightCapablePropertyOrItsComponent ∨
    (x.fuelProducedSoldAndUsedSolelyForSpaceFlight ∧ x.fuelNotAdaptableToOrdinaryVehicles)) ∧
    x.suborbitalOrbitalOrInterplanetarySpaceFlight ∧ x.intendedForLaunch

theorem SpaceProperty.qualified (x : SpaceProperty) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def spaceProperty := relief SpaceProperty.qualified .exemptBoth ⟨true,false,true,false,false,false⟩

theorem active_transit_lease_dates :
    let q : HistoricalOption := ⟨⟨2001,11,1⟩,true,true,true,true,true,true⟩
    q.eligible ∧ ¬({q with leaseOrSublease := ⟨2001,10,31⟩}).eligible ∧
    ({q with leaseOrSublease := ⟨2008,12,31⟩}).eligible ∧ ¬({q with leaseOrSublease := ⟨2009,1,1⟩}).eligible := by
  decide +kernel

end TaxLaw.CheckCorporate

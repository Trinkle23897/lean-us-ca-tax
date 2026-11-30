import TaxLaw.AgriDieselGallon

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive AviationSpecification where
  | d7566 | d1655FT | neither
  deriving Repr, DecidableEq, ToJson, FromJson

structure AircraftFuel where
  nonKeroseneLiquidForAircraft : Bool
  specification : AviationSpecification
  petroleumOrPalmDistillate : Bool
  independentCertificationSupplyChainAndData : Bool
  deriving Repr, ToJson, FromJson
def isSustainable (x : AircraftFuel) :=
  x.nonKeroseneLiquidForAircraft && x.specification != .neither && !x.petroleumOrPalmDistillate

inductive FuelAssessment where
  | greet | corsia | similarAviation | provisional
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FuelFeed where
  | glyceride | freeAcid | ester | manure | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure FuelProductionSite where
  service : Date
  producesTransport : Bool
  labor : LaborCompliance
  lastConstruction : Date
  credit45VThisYear : Bool
  hydrogen48a15ThisYear : Bool
  credit45QThisYear : Bool
  deriving Repr, ToJson, FromJson

def blockedFuelFacility (p : FuelProductionSite) :=
  p.credit45VThisYear || p.hydrogen48a15ThisYear || p.credit45QThisYear
def fuelLabor (p : FuelProductionSite) :=
  repairMet p.labor && (p.service.year < 2025 || p.labor.construction.all wageMet) &&
    (p.lastConstruction.stamp ≤ 20240923 || apprenticeshipMet p.labor.began p.labor.training)

/-- One sale line on one facility's Form 7218. The verified annual
    lifecycle rate may be negative for fuel produced in 2025.
    Labor data cover the applicable period only. -/
structure CleanFuelSale where
  yearBegan : Date
  production : Date
  sale : Date
  facility : FuelProductionSite
  transportSuitable : Bool
  aviation : AircraftFuel
  feed : FuelFeed
  coprocessedWithNonbiomass : Bool
  producedFromEligibleFuel : Bool
  assessment : FuelAssessment
  kgThousandths : Option Int
  registeredAtProduction : Bool
  usProductionIncludingPossessions : Bool
  specifiedForeign : Bool
  foreignInfluenced : Bool
  unrelatedUnder52 : Bool
  consolidatedGroupQualifyingResale : Bool
  otherRelatedResaleUnderGuidance : Bool
  ultimateBuyerUse : FuelBuyerUse
  gallonThousandths : Nat
  shareOfGrossSalesBps : Nat
  patrons : AgriculturalCooperative
  producerFeedVolumeSaleElectionsAndPublishedRateConfirmed : Bool
  deriving Repr, ToJson, FromJson

def relatedSaleOk (x : CleanFuelSale) :=
  x.unrelatedUnder52 || x.consolidatedGroupQualifyingResale || x.otherRelatedResaleUnderGuidance
def applicableFeed (f : FuelFeed) := f == .glyceride || f == .freeAcid || f == .ester
def prohibitedFuelEntity (x : CleanFuelSale) :=
  (x.specifiedForeign && x.yearBegan.stamp > 20250704) ||
  (x.foreignInfluenced && x.yearBegan.stamp > 20270704)
def approvedLifecycle (x : CleanFuelSale) :=
  x.assessment == .provisional ||
    (if isSustainable x.aviation then x.assessment != .greet else x.assessment == .greet)
def fuelKnown (x : CleanFuelSale) :=
  x.producerFeedVolumeSaleElectionsAndPublishedRateConfirmed && x.yearBegan.valid &&
    x.production.valid && x.sale.valid && x.yearBegan.year == 2025 && x.sale.valid2025 &&
    x.yearBegan.stamp ≤ x.sale.stamp && x.production.stamp ≤ x.sale.stamp &&
    x.facility.service.valid && x.facility.labor.began.valid && x.facility.lastConstruction.valid &&
    x.facility.labor.began.stamp ≤ x.facility.lastConstruction.stamp &&
    x.facility.lastConstruction.stamp ≤ x.facility.service.stamp &&
    x.facility.service.stamp ≤ x.production.stamp && x.shareOfGrossSalesBps ≤ 10000 &&
    x.kgThousandths.isSome && approvedLifecycle x &&
    (!x.producedFromEligibleFuel || x.production.stamp ≥ 20250704)
def qualifiedFuel (x : CleanFuelSale) :=
  fuelKnown x && x.production.year == 2025 && x.usProductionIncludingPossessions &&
    x.registeredAtProduction && !prohibitedFuelEntity x && x.facility.producesTransport &&
    !blockedFuelFacility x.facility && relatedSaleOk x && x.ultimateBuyerUse != .other &&
    x.transportSuitable && x.kgThousandths.any (· ≤ 50000) &&
    (!x.coprocessedWithNonbiomass || !applicableFeed x.feed) && !x.producedFromEligibleFuel &&
    (!isSustainable x.aviation || x.aviation.independentCertificationSupplyChainAndData)

def roundedFactor (kgThousandths : Int) : Nat :=
  DRD.ratio 1 5000 (50000-kgThousandths).toNat
def indexedFuelRate (x : CleanFuelSale) :=
  Production.fuelCents (isSustainable x.aviation) (fuelLabor x.facility)
def fuelCreditCents (x : CleanFuelSale) :=
  if qualifiedFuel x then
    DRD.ratio (roundedFactor (x.kgThousandths.getD 0) * indexedFuelRate x)
      100000000 (x.gallonThousandths*x.shareOfGrossSalesBps)
  else 0

theorem same_nonnegative_factor (n : Nat) : roundedFactor (n:Int) = Production.factorTenths n := by
  have h : (50000 - (n:Int)).toNat = 50000-n := by omega
  simp only [roundedFactor,Production.factorTenths,h]

def fuelLot (rate : Int) : CleanFuelSale :=
  let labor := {recordedWork 180 with construction := [corrected 181]}
  let plant := FuelProductionSite.mk ⟨2024,12,1⟩ true labor ⟨2024,9,23⟩ false false false
  ⟨⟨2025,1,1⟩,⟨2025,2,12⟩,⟨2025,7,1⟩,plant,true,⟨false,.neither,false,false⟩,.other,
   false,false,.greet,some rate,true,true,false,false,true,false,false,.burnBusiness,
   1000000,10000,ordinaryCoop,true⟩

theorem sale_factor_sign_and_ownership :
    fuelCreditCents (fuelLot (-5000)) = 116600 ∧ fuelCreditCents (fuelLot 25000) = 53000 ∧
    fuelCreditCents {(fuelLot 25000) with shareOfGrossSalesBps := 5000} = 26500 ∧
    roundedFactor 47500 = 1 ∧ roundedFactor 47501 = 0 ∧
    fuelCreditCents {(fuelLot 25000) with facility := {(fuelLot 25000).facility with
      credit45QThisYear := true}} = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw

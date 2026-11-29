import TaxLaw.PrintedProducts

namespace TaxLaw.Products
open Lean SourceReading California

def atleastHalf (part total : Nat) := total > 0 && part ≤ total && 2*part ≥ total
def sicFarm (code : Nat) := 111 ≤ code && code ≤ 291

inductive FarmItem where
  | animal | feed | seedsPlants | fertilizerAppliedToLand
  | diseasePreventionAdministered
  deriving Repr, ToJson, FromJson

def farmGrant (food sold : Bool) : FarmItem → Bool
  | .animal | .diseasePreventionAdministered => food
  | .feed | .seedsPlants | .fertilizerAppliedToLand => food || sold

/-- For operations with a time test, count operating hours of the
    machine. They are distinct from the owner's mix of activities.
    Rates and price thresholds in this classifier are for 2025 only. -/
inductive Sector where
  | superiorLaw (constitutionOrFederalLawBars : Bool)
  | utility (namedByMainsOrCogeneration : Bool)
  | lpg (sellerHouseholdUnservedPrimary qualifyingFarm : Bool) (tankGallons : Nat)
  | water (unservedResidentialHousehold : Bool) (gallons : Nat)
  | calGold (gov7551 : Bool)
  | bullion (qualifyingMetalsOrNumismatic registeredOrNotRequired : Bool) (singleQualifyingPriceCents : Nat)
  | builderVessel (byBuilder : Bool) (tons : Nat)
  | farmTool (ownOrAssistedSIC : Nat) (qualifyingImplementOrPart : Bool) (hours total : Nat)
  | timber (commercialHarvester offroadDesignedOrPart : Bool) (hours total : Nat)
  | aircraftFuel (nonJetMotorPropellant taxedPart2Nonrefundable : Bool)
  | motorFuel (section7326 : Bool)
  | farm (item : FarmItem) (ordinarilyFoodForHumansOrFoodOnLand regularSaleProducts : Bool)
  | biomass (grownForFuel wasteReplacesOilGasCoalAtPlant stillGasFromPurchasedCrude : Bool)
  | litter (poultryLitter ultimatelyFertilizerForResaleOrIncorporated : Bool)
  | additive (feedWaterDiseasePrimary foodOrRegularSale : Bool)
  | horse (reproductive soleIntentStatedBreeding : Bool)
  | container (customaryReturn soldEmptyPackForResale soldWithExemptContents
      withRetailContentsOrResoldForRefill emptyForShippingHumanFoodToBeSold : Bool)
  | blood (collectionStorageBlood33OrIntegralUnit : Bool)
  | species (listed bothNonprofitZoological : Bool)
  | railFreight (interstateOrForeign : Bool)
  | passenger (soldLeasedBackToDOT titleUnder14060 : Bool)
  | optionEnd (repealed6368_8 eligibleAtEntryBeforeRepeal exercisedAtLeaseEnd : Bool)
  | usedHome (usedMobileTaxedPart13 usedFloatingTaxed229 : Bool)
  | space (forSpaceFlightIntendedForLaunch capableComponentOrAboard exclusiveUnsuitableMotorFuel
      launchAbortedOrDestroyed : Bool)
  deriving Repr, ToJson, FromJson

def sector : Sector → Result
  | .superiorLaw a => on "6352" a
  | .utility a => on "6353" a
  | .lpg a b v => on "6353" ((a || b) && v ≥ 30)
  | .water a v => on "6353" (a && v ≥ 50)
  | .calGold a => on "6354" a
  | .bullion a b v => on "6355" (a && b && v ≥ 200000)
  | .builderVessel a t => on "6356" (a && t > 1000) .exemptSale
  | .farmTool c a h t => on "6356.5" (sicFarm c && a && atleastHalf h t) (.specifiedRate 50000)
  | .timber a b h t => on "6356.6" (a && b && atleastHalf h t) (.specifiedRate 50000)
  | .aircraftFuel a b => on "6357" (a && b)
  | .motorFuel a => on "6357.7" a (.specifiedRate 50000)
  | .farm g f s => on "6358" (farmGrant f s g)
  | .biomass a b c => if a || b then on "6358.1" true else on "6358.1" c .exemptUse
  | .litter a b => on "6358.2" (a && b)
  | .additive a b => on "6358.4" (a && b)
  | .horse a b => on "6358.5" (a && b) (.specifiedRate 50000)
  | .container r a b c d => on "6364" ((!r && a) || b || (r && c) || d)
  | .blood a => on "6364.5" a
  | .species a b => on "6366.5" (a && b)
  | .railFreight a => on "6368.5" a
  | .passenger a b => on "6368.7" (a && b)
  | .optionEnd a b c => on "6368.9" (a && b && c)
  | .usedHome a b => on "6379" (a || b)
  | .space a b c _ => on "6380" (a && (b || c))

def bar : Article "CA:6352" := ⟨rule sector "6352"⟩
def utilities : Article "CA:6353" := ⟨rule sector "6353"⟩
def californiaGold : Article "CA:6354" := ⟨rule sector "6354"⟩
def bullion : Article "CA:6355" := ⟨rule sector "6355"⟩
def builder : Article "CA:6356" := ⟨rule sector "6356"⟩
def airMotor : Article "CA:6357" := ⟨rule sector "6357"⟩
def agriculture : Article "CA:6358" := ⟨rule sector "6358"⟩
def containers : Article "CA:6364" := ⟨rule sector "6364"⟩
def usedHome : Article "CA:6379" := ⟨rule sector "6379"⟩
def flight : Article "CA:6380" := ⟨rule sector "6380"⟩
def agTools : Article "CA:6356.5" := ⟨rule sector "6356.5"⟩
def timber : Article "CA:6356.6" := ⟨rule sector "6356.6"⟩
def motorFuel : Article "CA:6357.7" := ⟨rule sector "6357.7"⟩
def agWaste : Article "CA:6358.1" := ⟨rule sector "6358.1"⟩
def litter : Article "CA:6358.2" := ⟨rule sector "6358.2"⟩
def animalDrug : Article "CA:6358.4" := ⟨rule sector "6358.4"⟩
def breeding : Article "CA:6358.5" := ⟨rule sector "6358.5"⟩
def blood : Article "CA:6364.5" := ⟨rule sector "6364.5"⟩
def endangered : Article "CA:6366.5" := ⟨rule sector "6366.5"⟩
def rail : Article "CA:6368.5" := ⟨rule sector "6368.5"⟩
def calTrans : Article "CA:6368.7" := ⟨rule sector "6368.7"⟩
def leaseEnd : Article "CA:6368.9" := ⟨rule sector "6368.9"⟩
def excludeFromMeasure : Article "CA:6351" :=
  ⟨direct (fun _ : Nat × Nat => true) (fun totalExempt => totalExempt.1-totalExempt.2)⟩

structure Fuel where
  airCommonCarrier : Bool
  directIntoAircraft : Bool
  internationalFinalDestination : Bool
  certificateQuantityPermitOrRegistration : Bool
  priceCents : Nat
  divertedOrUndocumented : Bool

def purchaseFuel (f : Fuel) :=
  f.airCommonCarrier && f.directIntoAircraft && f.internationalFinalDestination && f.certificateQuantityPermitOrRegistration

def international : Article "CA:6357.5" :=
  ⟨direct purchaseFuel (fun f => (Effect.exemptBoth,
    if f.divertedOrUndocumented then f.priceCents else 0, "Carrier deemed retailer at diversion or failure"))⟩

theorem space_cancellation (a b c : Bool) :
    sector (.space a b c true) = sector (.space a b c false) ∧
    (sector (.space false b c false)).effect = .noGrant := by simp [sector,on]

theorem metal_threshold :
    (sector (.bullion true true 199999)).effect = .noGrant ∧
    (sector (.bullion true true 200000)).effect = .exemptBoth ∧
    (sector (.bullion true false 200000)).effect = .noGrant := by decide +kernel

end TaxLaw.Products

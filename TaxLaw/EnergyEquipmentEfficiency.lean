import TaxLaw.OlderRenewableFacility
import TaxLaw.VerifiedHydrogen

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive PowerAsset where
  | solarPower | solarThermal | opticalFiber | electrochromic
  | geothermal | heatPump | fuelCell | microturbine | combined
  | smallWind | wasteHeat | electricStore | heatStore
  | biogas | microgrid | electedRenewable | electedHydrogen
  deriving Repr, DecidableEq, ToJson, FromJson

def sunPowerOrHeat (e : PowerAsset) := e == .solarPower || e == .solarThermal
def lightOrGlass (e : PowerAsset) := e == .opticalFiber || e == .electrochromic
def generatingType (e : PowerAsset) := !lightOrGlass e && e != .microgrid
def storageType (e : PowerAsset) := e == .electricStore || e == .heatStore

structure CombinedEnergy where
  thermalBtu : Nat := 0
  electricalAndMechanicalBtu : Nat := 0
  lowerHeatingValue : Nat := 0
  biomassSourceBps : Nat := 0
  electricalWatts : Nat := 0
  horsepower : Nat := 0
  sameSourceNoTransportOrDistribution : Bool := false
  deriving Repr, ToJson, FromJson

def usefulEnergy (q : CombinedEnergy) := q.thermalBtu+q.electricalAndMechanicalBtu
def meetsEfficiency (q : CombinedEnergy) := decide (5*usefulEnergy q > 3*q.lowerHeatingValue)
def biomassSystem (q : CombinedEnergy) := 9000 ≤ q.biomassSourceBps && q.biomassSourceBps ≤ 10000
def combinedEligible (q : CombinedEnergy) :=
  q.sameSourceNoTransportOrDistribution && 0 < q.lowerHeatingValue && 0 < usefulEnergy q &&
    5*q.thermalBtu ≥ usefulEnergy q && 5*q.electricalAndMechanicalBtu ≥ usefulEnergy q &&
    (meetsEfficiency q || biomassSystem q) && q.biomassSourceBps ≤ 10000 &&
    q.electricalWatts+q.horsepower > 0 &&
    q.electricalWatts*67000+50000000*q.horsepower ≤ 50000000*67000

def combinedCredit (q : CombinedEnergy) (amount : Nat) :=
  let numerator := 15000000*20000
  let denominator := q.electricalWatts*20000+15000000*q.horsepower
  let scaled := if numerator < denominator then DRD.ratio numerator denominator amount else amount
  if !combinedEligible q then 0 else
    if meetsEfficiency q then scaled else DRD.ratio (5*usefulEnergy q) (3*q.lowerHeatingValue) scaled

structure StorageAsset where
  qualifyingStorageFunction : Bool := false
  hvacInteriorAndThermalMedium : Bool := false
  transportOnly : Bool := false
  buildingOrStructure : Bool := false
  originalDate : Option Date := none
  existingBasis : Nat := 0
  beforeWh : Nat := 0
  afterWh : Nat := 0
  deriving Repr, ToJson, FromJson

def qualifiedExpansion (q : StorageAsset) (began : Date) :=
  q.originalDate.any (fun d => d.valid && d.stamp ≤ began.stamp &&
   (if q.beforeWh < 5000 then d.stamp < 20220816 && q.afterWh ≥ 5000
    else q.afterWh ≥ q.beforeWh+5000))
def storageSize (q : StorageAsset) (began : Date) :=
  q.afterWh ≥ 5000 && (if q.originalDate.isSome then qualifiedExpansion q began
    else q.existingBasis == 0 && q.beforeWh == 0)
def thermalStore (q : StorageAsset) :=
  q.hvacInteriorAndThermalMedium && !q.buildingOrStructure

structure EnergyEquipment where
  kind : PowerAsset
  conformsToTechnicalDefinition : Bool
  pool : Bool := false
  geothermalTransmission : Bool := false
  linearGenerator : Bool := false
  rotating : Bool := false
  efficiencyBps : Nat := 0
  combined : CombinedEnergy := {}
  excludedFromChpByElection : Bool := false
  store : StorageAsset := {}
  rawMethaneBps : Nat := 0
  concentratedMethaneBps : Nat := 0
  capturesForSaleOrUse : Bool := false
  monitoringGridAndLoads : Bool := false
  independentAndGridControlled : Bool := false
  bulkPowerSystem : Bool := false
  renewable : ResourceSite := resourceOwner .other
  hydrogen : Option CleanHydrogen := none
  designedEmissions1000 : Option Nat := none
  prior45V : Bool := false
  irrevocable : Bool := false
  deriving Repr, ToJson, FromJson

def turbineEligible (e : EnergyEquipment) (w : Nat) :=
  w > 0 && w < 2000000 && e.efficiencyBps ≥ 2600
def fuelCellEligible (e : EnergyEquipment) (w : Nat) :=
  e.efficiencyBps > 3000 && (if e.linearGenerator then w ≥ 1000 && !e.rotating else decide (w ≥ 500))
def gasUpgraded (e : EnergyEquipment) :=
  let methane := max e.rawMethaneBps e.concentratedMethaneBps
  5200 ≤ methane && methane ≤ 10000 && e.capturesForSaleOrUse
def controllerEligible (e : EnergyEquipment) (w : Nat) :=
  e.monitoringGridAndLoads && 4000 ≤ w && w ≤ 20000000 && e.independentAndGridControlled && !e.bulkPowerSystem
def hydrogenInvestmentRate (n : Nat) :=
  if n < 450 then 600 else if n < 1500 then 200 else if n < 2500 then 150 else if n ≤ 4000 then 120 else 0
def hydrogenInvestmentTest (p : OlderProject) (e : EnergyEquipment) :=
  let design := e.designedEmissions1000.getD 4001
  e.irrevocable && !e.prior45V && !p.priorOrCurrent.contains .sequestration &&
    p.service.year > 2022 && design ≤ 4000 && e.hydrogen.any (fun h =>
      h.owned && h.investmentElection && cleanKnown h && cleanOutput h && !h.anyPriorOrCurrent45QOnEquipment &&
      hydrogenClock h == p.service && h.labor.began == p.labor.began &&
      hydrogenInvestmentRate (lifecycleRate h) ≥ hydrogenInvestmentRate design)
def windElection (e : EnergyEquipment) := e.kind == .electedRenewable && windEnergy (legacyTech e.renewable.source)
def offshoreElection (e : EnergyEquipment) := e.kind == .electedRenewable && e.renewable.source == .offshoreWind

def assetTechnology (p : OlderProject) (e : EnergyEquipment) : Bool :=
  let w := p.nameplateWatts
  match e.kind with
  | .solarPower | .solarThermal => !e.pool
  | .opticalFiber | .electrochromic | .heatPump => true
  | .geothermal => !e.geothermalTransmission
  | .fuelCell => fuelCellEligible e w
  | .microturbine => turbineEligible e w
  | .combined => !e.excludedFromChpByElection && combinedEligible e.combined
  | .smallWind => w > 0 && w ≤ 100000
  | .wasteHeat => w > 0 && w ≤ 50000000 && (!combinedEligible e.combined || e.excludedFromChpByElection)
  | .electricStore => e.store.qualifyingStorageFunction && !e.store.transportOnly && storageSize e.store p.labor.began
  | .heatStore => thermalStore e.store && !e.pool && !combinedEligible e.combined
  | .biogas => gasUpgraded e
  | .microgrid => controllerEligible e w
  | .electedRenewable => e.irrevocable && p.service.year > 2008 && e.renewable.source != .irrigation &&
       earlierSite p e.renewable
  | .electedHydrogen => hydrogenInvestmentTest p e

def heatPumpBps (began : Date) :=
  if began.year < 2033 then 600 else if began.year == 2033 then 520 else if began.year == 2034 then 440 else 0
def legacyBaseRate (e : EnergyEquipment) (began : Date) : Nat :=
  match e.kind with
  | .solarPower | .solarThermal | .geothermal =>
     if began.year < 2025 then 600 else if began.stamp < 20250616 then 200 else 0
  | .heatPump => heatPumpBps began
  | .microturbine => if began.year < 2025 then 200 else 0
  | .electedHydrogen => if began.year < 2028 then hydrogenInvestmentRate (e.designedEmissions1000.getD 4001) else 0
  | _ => if began.year < 2025 then 600 else 0

def biomassTurbine (fraction : Nat) : CombinedEnergy :=
  ⟨40,20,120,fraction,20000000,0,true⟩
theorem biomass_efficiency_and_capacity :
    combinedCredit (biomassTurbine 8999) 12000 = 0 ∧
    combinedCredit (biomassTurbine 9000) 12000 = 7500 ∧
    combinedCredit {(biomassTurbine 9000) with thermalBtu := 9,electricalAndMechanicalBtu := 51} 12000 = 0 ∧
    combinedCredit {(biomassTurbine 9000) with electricalWatts := 50000001} 12000 = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw

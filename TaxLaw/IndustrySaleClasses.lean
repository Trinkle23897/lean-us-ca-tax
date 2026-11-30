import TaxLaw.FoodSalesAndMeals
import TaxLaw.MapEvidence
import TaxLaw.FuelClassification
import TaxLaw.BulkBullionTransaction
import TaxLaw.CountyDisasterAccounts
import TaxLaw.HistoricContractIncreases

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
def pipedSupplyRows (src : String) (p : UtilitySupply) : Plan RegionalEffect :=
  let ok := (utilityEffect p).any Prod.fst
  let v := p.item
  let eligible := fun b => retailCriterion (ok && b)
  let farmer := match v with | .propane _ _ _ _ code _ _ => Products.sicFarm code | _ => false
  ⟨src,[retailExempt ok,eligible (v matches .pipedService ..),
    eligible (v matches .propane ..) ++ regionalRow (localPropaneLevy p) "No §7284.3 relief.",
    regionalRow true "LPG household and agricultural qualifications.",
    retailCriterion (v matches .propane _ true false ..), retailCriterion farmer,
    eligible (v matches .water ..),eligible (v matches .byCogeneration ..),startsOn true ⟨2001,9,1⟩]⟩

structure HusbandryTool where
  vehicleCodeImplement : Bool
  usedInAgriculturalOperations : Bool
  intendedForOrdinarySale : Bool
  deriving Repr, ToJson, FromJson
def husbandryTool (q : HusbandryTool) :=
  EscapeRoll.farmerAsset q.vehicleCodeImplement q.usedInAgriculturalOperations q.intendedForOrdinarySale
def husbandryRows (src : String) (q : HusbandryTool) : Plan RegionalEffect :=
  ⟨src,[regionalRow (husbandryTool q) "Implement of husbandry." ++
    retailCriterion (q.usedInAgriculturalOperations && !q.intendedForOrdinarySale),retailCriterion q.vehicleCodeImplement]⟩

structure GeneralSalesLayers where
  date : Date
  base : Nat
  allPPM : Nat
  localAndDistrictPPM : Nat
  sections6051_2or6201_2PPM : Nat
  articleXIII35PPM : Nat
  sections6051_5or6201_5PPM : Nat
  deriving Repr, ToJson, FromJson
def excludedLayers (motor : Bool) (p : GeneralSalesLayers) :=
  p.localAndDistrictPPM+p.sections6051_2or6201_2PPM+p.articleXIII35PPM+
   if motor then p.sections6051_5or6201_5PPM else 0
def generalLayerRelief (motor eligible : Bool) (p : GeneralSalesLayers) :=
  let retained := excludedLayers motor p
  let charge := eligible && p.date.valid && retained ≤ p.allPPM
  regionalRow charge "Exempt rate and amount followed by retained rate and amount." ++
    rateOn charge (p.allPPM-retained) p.base ++ rateOn charge retained p.base ++
    seek (eligible && !charge) "Check date, applicable tax rates and disjoint levy components."
def reservedLocal := regionalRow true "Local and district taxes excluded."
def reservedRealignment := regionalRow true "Exclude §§6051.2 and 6201.2 and Article XIII §35."
structure HarvestMachine where
  layers : GeneralSalesLayers
  implementOrItsPart : HusbandryTool
  producerOrAssistedProducerSIC1987 : Nat
  commercialTimberHarvester : Bool
  offRoadTimberDesignOrPart : Bool
  agriculturalProductionAndHarvestOrTimberHarvestMinutes : Nat
  totalMinutes : Nat
  deriving Repr, ToJson, FromJson
def harvestRows (src : String) (p : HarvestMachine) : Plan RegionalEffect :=
  let days := p.layers.date.stamp ≥ 20010901 && p.layers.date.valid
  let primary := Products.atleastHalf p.agriculturalProductionAndHarvestOrTimberHarvestMinutes p.totalMinutes
  let award := fun b => generalLayerRelief false (days && primary && b) p.layers
  let endRows := [reservedLocal,reservedRealignment,startsOn true ⟨2001,9,1⟩]
  let farmer := Products.sicFarm p.producerOrAssistedProducerSIC1987
  let farm := husbandryTool p.implementOrItsPart
  if src == "6356.5" then
    ⟨src,[award (farmer && farm),regionalRow true "Agricultural operations or assistance with production or harvest.",
      retailCriterion farmer,retailCriterion farm] ++ endRows⟩
  else
    ⟨src,[award (p.commercialTimberHarvester && p.offRoadTimberDesignOrPart),
      regionalRow true "Board may adopt and revise emergency equipment regulations.",retailCriterion p.commercialTimberHarvester] ++ endRows⟩
inductive RetailFuelClass where
  | gasoline | aviationGasoline | jet | diesel | kerosene | lpg | naturalGas | alcohol | racing | other
  deriving Repr, DecidableEq, ToJson, FromJson
def retailMotorFuel (f : RetailFuelClass) :=
  FuelSale.motorFuel (f == .gasoline) (f == .aviationGasoline) (f == .jet) (f == .diesel) (f == .kerosene)
    (f == .lpg) (f == .naturalGas) (f == .alcohol) (f == .racing)
def gasolineSalesRows (src : String) (x : RetailFuelClass × GeneralSalesLayers) : Plan RegionalEffect :=
  let (fuel,p) := x
  let operative := p.date.valid && p.date.stamp ≥ 20100701
  ⟨src,[generalLayerRelief true (operative && retailMotorFuel fuel) p,reservedLocal,
    reservedRealignment ++ regionalRow true "Also exclude §§6051.5 and 6201.5.",
    regionalRow operative "Board and Finance estimates under §§7102 and 7104.2 must reflect no state motor-fuel sales or use tax revenue."]⟩

structure IndexedMetalTrade where
  date : Date
  sale : Exchange
  latestUpdate : Option ThresholdUpdate
  deriving Repr, ToJson, FromJson
def publishedMetalLimit (d : Date) :=
  if d.stamp < 20090101 then 1000 else if d.stamp < 20230701 then 1500 else 2000
def metalThresholdToday (x : IndexedMetalTrade) : Option Nat := do
  guard x.date.valid
  let current := publishedMetalLimit x.date
  let some u := x.latestUpdate | return current
  guard (u.operativeDollars ≥ 1000 && u.operativeDollars%500 == 0 && u.regulationEffective.all Date.valid)
  let (n,day) ← bulkIncrease u
  if x.date.year < u.forYear then return current
  return max current (if day.any (· ≤ x.date.stamp) then n else u.operativeDollars)
def indexedMetalBase (x : IndexedMetalTrade) :=
  (metalThresholdToday x).map fun limit =>
    let lots := eligibleLots x.sale
    if x.sale.sellerOrIntermediaryRegisteredOrRegistrationNotRequired && worth lots ≥ 100*limit then priceOf lots else 0
def metalMarketRows (src : String) (x : IndexedMetalTrade) : Plan RegionalEffect :=
  let u := x.latestUpdate
  let update := u.bind bulkIncrease
  let n := metalThresholdToday x
  let base := indexedMetalBase x
  let lots := eligibleLots x.sale
  let valid := update.isSome
  let y := (u.map (·.forYear)).getD 0
  let day := update.bind Prod.snd
  let raised := valid && u.any (fun t => projected t ≥ minimumChange t)
  let amount := fun f => regionalAmount valid (100*((u.map f).getD 0))
  ⟨src,[regionalRow base.isSome "Exempt consideration from eligible lots." ++ regionalAmount base.isSome (base.getD 0) ++
      seek base.isNone "Review adjustment and dates.",
    regionalRow n.isSome "Market value and operative threshold." ++ regionalAmount n.isSome (worth lots) ++
      regionalAmount n.isSome (100*n.getD 0),
    regionalRow true "Adjust $1,000 base annually.",
    dueOn valid ⟨y-1,if y == 1995 then 9 else 10,1⟩ ++
      measured valid ((u.map (fun t => 100*(projected t : Rat)/divisor t)).getD 0),
    regionalAmount raised (100*((update.map Prod.fst).getD 0)) ++
      startsOn (day.isSome && y < 2023) (scheduleDate (day.getD 0)),amount (fun t => 500+max 1000 t.operativeDollars),
    regionalRow true "Deferred effective dates control.",startsOn true ⟨2023,7,1⟩,
    startsOn (y ≥ 2024 && day.isSome) (scheduleDate (day.getD 0)) ++ seek (raised && day.isNone)
      "Increase awaits regulation and second following calendar quarter.",
    regionalRow true "Legal metal money, past, present or future, and American Arts gold medallions are monetized.",
    retailCriterion x.sale.sellerOrIntermediaryRegisteredOrRegistrationNotRequired]⟩
def farmingRates : GeneralSalesLayers := ⟨⟨2025,4,1⟩,200000,72500,12500,5000,5000,0⟩
def harvestEquipment (timber : Bool) : HarvestMachine := ⟨farmingRates,⟨false,!timber,false⟩,111,timber,timber,50,100⟩
def coinsAtLimit (reached : Bool) : IndexedMetalTrade :=
  ⟨⟨2025,5,1⟩,discountMetal (if reached then 1 else 0),some (simulatedAdjustment 125000)⟩
theorem metal_and_harvest_thresholds :
    indexedMetalBase (coinsAtLimit true) = some 189000 ∧
    indexedMetalBase (coinsAtLimit false) = some 0 ∧
    metalThresholdToday {coinsAtLimit true with date := ⟨2025,7,1⟩} = some 2500 ∧
    husbandryTool ⟨false,true,true⟩ = false ∧
    retailMotorFuel .aviationGasoline = true ∧ retailMotorFuel .jet = false ∧
    excludedLayers true farmingRates = 22500 := by decide +kernel
end TaxLaw.StateProcedureLaw

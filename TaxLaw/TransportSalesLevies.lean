import TaxLaw.MarketEntries
import TaxLaw.VehicleManufacturerCharges
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

namespace TransportSaleInstances
deriving instance Repr, BEq, ToJson, FromJson for SpecialExcise.Body, SpecialExcise.SpecialBody
end TransportSaleInstances

inductive InitialSale where
  | sale | belowMarketNonArm | firstUse | manufacturingInput | resale
  | leased (termMonths : Nat)
  deriving Repr, BEq, ToJson, FromJson

structure EquipmentAddition where
  day : California.Date
  priceInstalled : Nat
  replacement : Bool
  deriving Repr, ToJson, FromJson

inductive FarmDesign where
  | process | haul | spread | load
  deriving Repr, BEq, ToJson, FromJson

structure VehicleFirstSale where
  day : California.Date
  body : SpecialExcise.Body
  grossPounds : Nat
  combinedPounds : Nat
  saleOrAcquisitionPrice : Nat
  specialty : SpecialExcise.SpecialBody := .none
  chassis : Bool := false
  farmFunctions : List FarmDesign := []
  firstTransaction : Bool := true
  transaction : InitialSale := .sale
  manufacturerOrImporter : Bool := false
  controlledSeller : Bool := false
  permanentRetailMarkupEstablished : Bool := false
  specialLeaseExclusion : Bool := false
  armLengthLowestEstablished : Option Nat := none
  constructiveRetailPrice : Nat := 0
  toMakeReady : Nat := 0
  includedExcise : Nat := 0
  includedSeparatelyChargedSalesTax : Nat := 0
  usedComponentFirstUser : Nat := 0
  lessorParts : Nat := 0
  -- True only when assembly is the sole alleged reason to restart first-sale treatment.
  merelyCombinedListedEquipment : Bool := false
  remanufactureFromRepairs : Bool := false
  originallyTaxable : Bool := true
  costOfWork : Nat := 0
  comparableNewPrice : Nat := 0
  priorTireTaxCents : Nat := 0
  firstUse : Option California.Date := none
  earlierArticleTaxable : Bool := false
  installed : List EquipmentAddition := []
  deriving Repr, ToJson, FromJson

def repairSafeHarbor (x : VehicleFirstSale) :=
  x.remanufactureFromRepairs && x.originallyTaxable && 4*x.costOfWork ≤ 3*x.comparableNewPrice
def eligibleSale4051 (x : VehicleFirstSale) :=
  x.day.stamp < 20281001 && SpecialExcise.weighs x.grossPounds x.combinedPounds x.body &&
    !SpecialExcise.excludedBody x.specialty && !repairSafeHarbor x && !x.merelyCombinedListedEquipment &&
    SpecialExcise.firstSale x.firstTransaction
      (x.transaction == .resale || x.transaction == .manufacturingInput) false
def retailer4052 (x : VehicleFirstSale) :=
  !(x.manufacturerOrImporter || (x.controlledSeller && !x.permanentRetailMarkupEstablished))
def base4052 (x : VehicleFirstSale) :=
  x.saleOrAcquisitionPrice+x.toMakeReady-x.includedExcise-x.includedSeparatelyChargedSalesTax-
    x.usedComponentFirstUser
def markup4052 (x : VehicleFirstSale) :=
  if x.body == .trailer || x.remanufactureFromRepairs then 0 else 4
def leaseMonths4052 (x : VehicleFirstSale) :=
  match x.transaction with | .leased n => some n | _ => none

def retailPriceCents (x : VehicleFirstSale) :=
  let retail := retailer4052 x
  let presumed (v : Nat) := v*(100+markup4052 x)
  let use := 100*x.armLengthLowestEstablished.getD x.constructiveRetailPrice
  match x.transaction with
  | .sale => if retail then 100*base4052 x else presumed (base4052 x)
  | .firstUse => use
  | .belowMarketNonArm => 100*x.constructiveRetailPrice
  | .leased months =>
    if x.specialLeaseExclusion then 100*x.constructiveRetailPrice
    else if retail then presumed (base4052 x+x.lessorParts)
    else if months < 12 then use else presumed x.constructiveRetailPrice
  | _ => 0

def timelyParts (x : VehicleFirstSale) :=
  let start := x.firstUse.getD x.day
  x.installed.filter (fun i => !i.replacement && i.day.stamp < 20281001 &&
    i.day.stamp ≥ start.stamp && i.day.stamp ≤ (Procedure.months start 6).stamp)
def partsAdded (x : VehicleFirstSale) := ((timelyParts x).map EquipmentAddition.priceInstalled).sum
def installedExcise (x : VehicleFirstSale) :=
  if (eligibleSale4051 x || x.earlierArticleTaxable) && partsAdded x > 1000
  then 12*partsAdded x else 0
def grossVehicleCents (x : VehicleFirstSale) :=
  if eligibleSale4051 x then (12*retailPriceCents x+50)/100 else 0

def heavySaleRows (x : VehicleFirstSale) : TradeRows :=
  let q := eligibleSale4051 x
  let gross := grossVehicleCents x
  let tax (b : Bool) := ratioIf b gross 100
  let body (k : SpecialExcise.Body) (frame : Bool) := tax (q && x.body == k && x.chassis == frame)
  let light (k : SpecialExcise.Body) := valueIf (x.body == k && !SpecialExcise.weighs x.grossPounds x.combinedPounds k) 0
  let parts := installedExcise x
  let credit := ratioIf q (min gross x.priorTireTaxCents : Nat) 100

  List.flatten
    [[[tax true],
      [body .truck true],
      [body .truck false],
      [body .trailer true],
      [body .trailer false],
      [tax (q && x.body == .tractor)],
      [light .truck],
      [light .trailer]],
     List.replicate 3 [light .tractor],
     [[tax q]],
     List.replicate 3 [valueIf (q || x.earlierArticleTaxable) (partsAdded x)],
     [[dateIf (q || x.earlierArticleTaxable) (Procedure.months (x.firstUse.getD x.day) 6)],
      [ratioIf true parts 100],
      [valueIf (partsAdded x ≤ 1000) 0],
      [countIf true (x.installed.filter EquipmentAddition.replacement).length],
      [valueIf (partsAdded x ≤ 1000) 0],
      [traceIf (parts > 0) "Installer secondarily liable"],
      [valueIf (x.day.stamp ≥ 20281001) 0]],
     List.replicate 4 [credit]]


def heavySalePriceRows (x : VehicleFirstSale) : TradeRows :=
  let q := eligibleSale4051 x
  let price (b : Bool) := ratioIf (q && b) (retailPriceCents x) 100
  let amt (v : Nat) := valueIf q v
  let lease := leaseMonths4052 x
  let long := lease.any (fun n => n ≥ 12)
  let factory := !retailer4052 x

  List.flatten
    [[[price true],
      [price true],
      [price lease.isSome],
      [price (x.transaction == .firstUse)],
      [valueIf (x.transaction == .manufacturingInput) 0],
      [price (x.transaction == .firstUse)],
      [amt (base4052 x)],
      [amt x.toMakeReady],
      [amt (x.includedExcise+x.includedSeparatelyChargedSalesTax+x.usedComponentFirstUser)],
      [amt x.includedExcise],
      [amt x.includedSeparatelyChargedSalesTax]],
     List.replicate 3 [amt x.usedComponentFirstUser],
     [[amt x.saleOrAcquisitionPrice],
      [price (x.transaction == .belowMarketNonArm)],
      [price long],
      [price long],
      [valueIf (long && !factory) (base4052 x)],
      [valueIf (long && !factory) x.lessorParts],
      [ratioIf long (markup4052 x) 100],
      [ratioIf long (markup4052 x) 100],
      [price (lease.isSome && x.specialLeaseExclusion)],
      [price factory],
      [price factory],
      [ratioIf factory (markup4052 x) 100],
      [traceIf (x.controlledSeller && factory) "Related seller"],
      [traceIf (x.controlledSeller && factory) "Related seller"],
      [traceIf (x.controlledSeller && !factory) "Permanent retail exception"],
      [traceIf x.merelyCombinedListedEquipment "Assembly alone insufficient"],
      [traceIf x.merelyCombinedListedEquipment "Assembly alone insufficient"],
      [checkIf q "Apply 4216 partial-payment rules to installments"],
      [countIf long (lease.getD 0)],
      [valueIf (repairSafeHarbor x) 0],
      [traceIf (x.remanufactureFromRepairs && !x.originallyTaxable) "Original nontaxability defeats repair harbor"],
      [traceIf (x.transaction == .resale) "Invoice resale declaration permitted"]]]

def heavyDesignRows (x : VehicleFirstSale) : TradeRows :=
  let k := x.specialty
  let except (s : SpecialExcise.SpecialBody) := valueIf (k == s) 0
  let farm (f : FarmDesign) := valueIf (k == .specifiedFarm && x.farmFunctions.contains f) 0

  List.flatten
    [[[valueIf (SpecialExcise.excludedBody k) 0]],
     List.replicate 3 [except .verifiedCamping],
     [[except .specifiedFarm],
      [farm .process],
      [farm .haul],
      [farm .spread],
      [farm .load],
      [valueIf (k == .specifiedFarm && x.farmFunctions.length > 1) 0],
      [except .house],
      [except .ambulanceOrHearse]],
     List.replicate 3 [except .mountedConcretePreparation],
     List.replicate 3 [except .removableTrashOnlyContainer],
     [[except .dualNotPiggyback]],
     List.replicate 4 [except .mobileMachinery],
     List.replicate 3 [except .idlingReduction],
     [[valueIf (match k with | .insulation r => r ≥ 35 | _ => false) 0]]]


structure TransportInvoice where
  heavy : VehicleFirstSale
  newTiresSoldWithVehicle : List NewTires
  otherAutos : List NewPassengerCars
  deriving Repr, ToJson, FromJson

structure TransportTax where
  priceCents : Nat
  grossVehicleCents : Nat
  manufacturerTireTaxCents : Nat
  tireCreditCents : Nat
  afterSaleCents : Nat
  gasGuzzlerCents : Nat
  combinedCents : Nat
  deriving Repr, DecidableEq, ToJson

def priceTransport (q : TransportInvoice) : Option TransportTax := do
  let x := q.heavy
  guard (x.day.valid && x.firstUse.all California.Date.valid &&
    x.installed.all (fun a => a.day.valid) && q.newTiresSoldWithVehicle.all tireUnitsEstablished)
  let sale := grossVehicleCents x
  let tire := ((q.newTiresSoldWithVehicle.map tireMillCharges).sum+500)/1000
  let credit := min sale (x.priorTireTaxCents+tire)
  let parts := installedExcise x
  let autos := 100*(q.otherAutos.map passengerTax).sum
  return ⟨retailPriceCents x,sale,tire,credit,parts,autos,sale-credit+tire+parts+autos⟩

def heavyVehicle : VehicleFirstSale :=
  {day := ⟨2025,1,10⟩, body := .truck,grossPounds := 34000,combinedPounds := 34000,
   saleOrAcquisitionPrice := 90000, manufacturerOrImporter := true,
   installed := [⟨⟨2025,7,10⟩,1001,false⟩]}
def transportExample : TransportInvoice := ⟨heavyVehicle,[wideTire false],[lastTaxedCar]⟩
theorem same_vehicle_tire_credit :
    priceTransport transportExample = some ⟨9360000,1123200,945,945,12012,100000,1235212⟩ :=
  by decide +kernel
theorem accessories_sum_and_cutoff :
    installedExcise {heavyVehicle with installed := [⟨⟨2025,7,10⟩,1000,false⟩,⟨⟨2025,7,11⟩,1,false⟩]} = 0 ∧
    installedExcise heavyVehicle = 12012 := by decide +kernel

def transportSalesCalcRule (k : String) (x : TransportInvoice) : Option (Resolution TransportTax) := do
  guard (["US:4051","US:4052","US:4053","US:4064","US:4071","US:4072"].contains k)
  let r ← priceTransport x
  return .onlyWhen true r r

theorem transportSalesCalc_exact (k : String) (x : TransportInvoice) (r : TransportTax) :
    resolve (transportSalesCalcRule k) x = some r ↔ permits (transportSalesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive TransportTaxIssue where
  | heavySale (facts : VehicleFirstSale)
  | heavySalePrice (facts : VehicleFirstSale)
  | heavyDesign (facts : VehicleFirstSale)
  | guzzlerSales (facts : NewPassengerCars)
  | tireDispositions (facts : NewTires)
  | tireDefinitions (facts : NewTires)
  deriving Repr, ToJson, FromJson

def transportSalesPlan : TransportTaxIssue → Plan TradeEffect
  | .heavySale x => ⟨"US:4051",heavySaleRows x⟩
  | .heavySalePrice x => ⟨"US:4052",heavySalePriceRows x⟩
  | .heavyDesign x => ⟨"US:4053",heavyDesignRows x⟩
  | .guzzlerSales x => ⟨"US:4064",guzzlerSalesRows x⟩
  | .tireDispositions x => ⟨"US:4071",tireDispositionsRows x⟩
  | .tireDefinitions x => ⟨"US:4072",tireDefinitionsRows x⟩

abbrev transportSalesRule := readPlan transportSalesPlan
theorem transportSales_cases (k : String) (x : TransportTaxIssue) (v : Judgments TradeEffect) :
    resolve (transportSalesRule k) x = some v ↔ permits (transportSalesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw

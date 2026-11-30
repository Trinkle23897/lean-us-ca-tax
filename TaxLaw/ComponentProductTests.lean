import TaxLaw.CriticalMineralGrade
import TaxLaw.IndustrialCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open Production (Component)

inductive InverterClass where
  | large | utility | commercial | home | singleModule | distributed
  deriving Repr, DecidableEq, ToJson, FromJson
structure InverterFacts where
  category : InverterClass
  dcToAcEndProductSuitableForCategory : Bool
  volts : Nat
  phases : Nat
  wattsAC : Nat
  certifiedDistributedSystem : Bool
  deriving Repr, ToJson, FromJson

def singleVoltage (i : InverterFacts) := i.phases == 1 && (i.volts == 120 || i.volts == 240)
def tripleVoltage (i : InverterFacts) := i.phases == 3 && (i.volts == 208 || i.volts == 480)
def commercialVoltage (i : InverterFacts) :=
  tripleVoltage i || (i.phases == 3 && (i.volts == 600 || i.volts == 800))
def inverterTest (i : InverterFacts) :=
  i.dcToAcEndProductSuitableForCategory && i.wattsAC > 0 &&
  match i.category with
  | .large => decide (i.wattsAC > 1000000)
  | .utility => i.phases == 3 && i.volts ≥ 600 && i.wattsAC > 125000 && i.wattsAC ≤ 1000000
  | .commercial => commercialVoltage i && i.wattsAC ≥ 20000 && i.wattsAC ≤ 125000
  | .home => singleVoltage i && i.wattsAC ≤ 20000
  | .singleModule => (singleVoltage i || tripleVoltage i) && i.wattsAC ≤ 650
  | .distributed => i.certifiedDistributedSystem && i.wattsAC ≤ 150000
def inverterType : InverterClass → Component
  | .large => .central | .utility => .utility | .commercial => .commercial
  | .home => .residential | .singleModule | .distributed => .microOrDistributed

def inverterRows (input : Option InverterFacts) : CreditRows :=
  let i := input.getD ⟨.large,false,0,0,0,false⟩
  let yes := input.isSome && i.dcToAcEndProductSuitableForCategory
  let ofClass := fun (c : InverterClass) => yes && i.category == c
  let good := fun (c : InverterClass) => ofClass c && inverterTest i
  let watts := fun (c : InverterClass) => [countWhen (good c) i.wattsAC]
  let voltage := fun (c : InverterClass) (b : Bool) => [countWhen (ofClass c && b) i.volts]
  [[note yes "End product converts qualifying DC sources to AC."],
   watts .large, watts .commercial,
   [note (ofClass .commercial) "Commercial or utility suitability."],
   voltage .commercial (commercialVoltage i), watts .commercial, watts .distributed,
   [note (ofClass .distributed && i.certifiedDistributedSystem) "Distributed wind application."],
   watts .distributed,[note i.certifiedDistributedSystem "Accredited AWEA 9.1-2009 or approved revision."],
   watts .singleModule,[note (ofClass .singleModule) "Single-module suitability."],
   voltage .singleModule (singleVoltage i || tripleVoltage i),
   voltage .singleModule (singleVoltage i),voltage .singleModule (tripleVoltage i),watts .singleModule,
   watts .home,[note (ofClass .home) "Residential suitability."],voltage .home (singleVoltage i),watts .home,
   watts .utility,[note (ofClass .utility) "Commercial or utility suitability."],
   voltage .utility (i.phases == 3 && i.volts ≥ 600),watts .utility]

inductive WaferProduction where
  | direct | ingotAndSlicing | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive FastenerFunction where
  | foundation | drive | segments | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CellStorage where
  electrodesOrModuleEquipmentConfirmed : Bool
  ratedWh : Nat
  maximumDischargeWatts : Nat
  densityWhPerLiter : Nat
  hydrogenVehicle : Bool
  connectedCells : Nat
  deriving Repr, ToJson, FromJson

def cellEligible (b : CellStorage) :=
  b.electrodesOrModuleEquipmentConfirmed && b.densityWhPerLiter ≥ 100 && b.ratedWh ≥ 12
def moduleEligible (b : CellStorage) :=
  b.electrodesOrModuleEquipmentConfirmed && b.connectedCells != 1 &&
    b.ratedWh ≥ (if b.hydrogenVehicle then 1000 else 7000)

inductive ComponentItem where
  | mineral (g : MineralGrade) (qualifiedCost : Nat)
  | inverter (i : InverterFacts)
  | wafer (route : WaferProduction) (perWaferSquareCm batchSquareMeterThousandths : Nat)
  | polysilicon (purityPpb grams : Nat)
  | fastener (role : FastenerFunction) (grams : Nat)
  | batteryCell (b : CellStorage)
  | batteryModule (b : CellStorage)
  | otherDefinedComponent (c : Component) (unitThousandths : Nat)
  deriving Repr, ToJson, FromJson

def componentClass : ComponentItem → Component
  | .mineral g _ => if g.product == .steelmakingCoal then .cokingCoal else .mineral
  | .inverter i => inverterType i.category
  | .wafer .. => .wafer
  | .polysilicon .. => .silicon
  | .fastener .. => .fastener
  | .batteryCell _ => .cell
  | .batteryModule b => if b.connectedCells == 0 then .moduleWithout else .moduleWith
  | .otherDefinedComponent c _ => c
def itemQuantity : ComponentItem → Nat
  | .mineral _ dollars => 1000*dollars
  | .inverter i => 1000*i.wattsAC
  | .batteryCell b | .batteryModule b => b.ratedWh
  | .wafer _ _ n | .polysilicon _ n | .fastener _ n | .otherDefinedComponent _ n => n
def itemStorage : ComponentItem → Option CellStorage
  | .batteryCell b | .batteryModule b => some b
  | _ => none
def itemMineral : ComponentItem → Option MineralGrade
  | .mineral g _ => some g
  | _ => none
def itemInverter : ComponentItem → Option InverterFacts
  | .inverter i => some i
  | _ => none
def windPart (c : Component) :=
  ([.blade,.nacelle,.tower,.fixed,.floating,.vessel] : List Component).contains c
def solarPart (c : Component) :=
  ([.photoCell,.wafer,.silicon,.backsheet,.solarModule,.torqueTube,.fastener] : List Component).contains c
def itemEligible : ComponentItem → Bool
  | .mineral g _ => mineralPass g
  | .inverter i => inverterTest i
  | .wafer route size _ => route != .other && size ≥ 240
  | .polysilicon purity _ => 999999990 ≤ purity && purity ≤ 1000000000
  | .fastener role _ => role != .other
  | .batteryCell b => cellEligible b
  | .batteryModule b => moduleEligible b
  | .otherDefinedComponent c _ =>
    windPart c || ([.photoCell,.backsheet,.solarModule,.torqueTube,.electrode] : List Component).contains c

def productRows (x : ComponentItem) (form : Bool) : CreditRows :=
  let c := componentClass x
  let pass := form && itemEligible x
  let q := fun (v : Component) => pass && c == v
  let allows := fun (v : Component) => [fractional (q v) (Production.unitRate v) 10000]
  let route := match x with | .wafer r .. => r | _ => WaferProduction.other
  let role := match x with | .fastener a _ => a | _ => FastenerFunction.other
  let mod := q .moduleWith || q .moduleWithout
  let foundations := q .fixed || q .floating
  let size := (itemStorage x).map CellStorage.ratedWh
  let tube := fun (s : String) => [note (q .torqueTube) s]
  [[note (pass && solarPart c) "Qualified solar component."],
   allows .solarModule,allows .photoCell,allows .wafer,allows .silicon,
   [note (q .torqueTube || q .fastener) "Tracker support or fastener."],allows .backsheet,
   [note (q .photoCell) "Smallest semiconductor element directly converting light."],
   [note (q .wafer) "Wafer of at least 240 square centimeters."],
   [note (q .wafer) "Single manufacturer."],
   [note (q .wafer && route == .direct) "Direct or deposition route."],
   [note (q .wafer && route == .ingotAndSlicing) "Ingot and slicing route."],
   [note (q .wafer) "Cell substrate or absorber layer."],
   [note (q .backsheet) "Insulating, protective backsheet."],
   allows .silicon,[note (q .silicon) "Suitable solar manufacturing grade."],
   [countWhen (q .silicon) 999999990],
   allows .solarModule,[note (q .solarModule) "Protected assembly suitable for solar electricity."],
   [note (q .solarModule) "Installation ready."],
   [note (q .torqueTube || q .fastener) "Mechanical solar tracking system."],
   tube "Steel structural support.",tube "Part of tracker.",tube "Any cross section.",
   tube "Separate segments permitted.",tube "Spans foundation posts.",tube "Supports panels with mounting attachment.",
   tube "Drive system rotates support.",allows .fastener,
   [note (q .fastener && role == .foundation) "Tracker foundation connection."],
   [note (q .fastener && role == .drive) "Torque tube to drive."],
   [note (q .fastener && role == .segments) "Connection of tube segments."],
   [note (pass && windPart c) "Qualified wind component."],
   allows .blade,allows .nacelle,allows .tower,[note foundations "Offshore foundation."],allows .vessel,
   [note (q .blade) "Wind-converting airfoil."],
   [note foundations "Foundation securing offshore turbine."],allows .fixed,allows .floating,
   [note (q .nacelle) "Tower-top drivetrain assembly."],
   [note (q .vessel) "Purpose-built or retrofitted for offshore wind components."],
   [note (q .tower) "Tubular or lattice support."],
   [note (mod || q .cell || q .electrode) "Qualified battery component."],
   allows .electrode,allows .cell,[note mod "Battery module."],
   [note (q .electrode) "Active materials or foil supporting required electrochemical processes."],
   allows .cell,[note (q .cell) "At least one electrode of each polarity."],
   [countWhen (q .cell) (((itemStorage x).map CellStorage.densityWhPerLiter).getD 0)],
   [countWhen (q .cell) (size.getD 0)],
   [note mod "Complete module."],
   [note (q .moduleWith) "At least two cells connected for specified end use."],
   [note (q .moduleWithout) "Module without battery cells."],
   [countWhen mod (size.getD 0)],
   [note mod "All essential equipment present."]]

theorem no_inverter_class_shortcut (n : Nat) :
    itemEligible (.otherDefinedComponent .commercial n) = false := rfl

theorem adjacent_inverter_classes :
    inverterTest ⟨.commercial,true,600,3,125000,false⟩ = true ∧
    inverterTest ⟨.utility,true,600,3,125000,false⟩ = false ∧
    inverterTest ⟨.utility,true,600,3,125001,false⟩ = true ∧
    inverterTest ⟨.commercial,true,480,1,125000,false⟩ = false := by decide +kernel

end TaxLaw.BusinessCreditsLaw

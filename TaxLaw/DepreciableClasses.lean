import TaxLaw.DepreciationByHolder

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

inductive MacrsKind where
  | ordinary | racehorse | otherHorse | rentToOwn | auto | semiconductor | phoneSwitch
  | computer | peripheral | phoneStation | medicalLab | research1245
  | power48l | ocean48l | newFarmEquipment | clean45Y48E
  | railTrack | raceComplex | alaskaPipe | gatheringLine
  | livestock | greenhouse | mushrooms | treeOrVine | meter | grid
  | wastewater | phoneDistribution | retailFuel1250 | gasGrading | saleTransmission1245
  | gasDistribution | buildingInterior | electricGrading | railroadGrading
  | waterUtility | municipalSewer | building | other1250 | noLifeReal1245
  | film | recordedSound
  deriving Repr, BEq, ToJson, FromJson

inductive ComplexPart where
  | permanentTrack | ancillary | supportFacility | appurtenance | transportAdminHotelWarehouse
  deriving Repr, BEq, ToJson, FromJson

inductive WellheadDelivery where
  | none | processing | interstate | intrastate | distributorOrConsumer
  deriving Repr, BEq, ToJson, FromJson

structure RecoveryAsset where
  kind : MacrsKind
  placed : Date
  classLifeMonths : Nat := 0
  original : Bool := true
  grossRent : Nat := 0
  ownerUseRentValue : Nat := 0
  livingAccommodationRentIncludingOwner : Nat := 0
  majorityTransientLodging : Bool := false
  madeByTaxpayerAfterNonresBuildingService : Bool := false
  enlargement : Bool := false
  elevatorEscalator : Bool := false
  internalFramework : Bool := false
  agePastSecondBirthday : Bool := false
  agePastTwelfthBirthday : Bool := false
  contract : ExpenseLaw.LeaseOption := ExpenseLaw.ownLastPayment 20000
  programmableProcessingWithCPU : Bool := false
  controlledByComputer : Bool := false
  partOfOtherEquipment : Bool := false
  officeMachine : Bool := false
  amusement : Bool := false
  patientCareHighTech : Bool := false
  capacityKW : Nat := 0
  grainBinGinFenceLand : Bool := false
  complex : ComplexPart := .permanentTrack
  commonOwnershipWithTrack : Bool := true
  onPermanentSite : Bool := true
  paidPublicRacesIn36Months : Nat := 0
  pipe : ExpenseLaw.AlaskaPipe := ExpenseLaw.pipeSize 0
  fercGathering : Bool := false
  firstDelivery : WellheadDelivery := .none
  specialAgriculturalDesignConstructionUse : Bool := false
  housesEquipment : Bool := false
  permittedCareOrMaintenanceSpaceOnly : Bool := false
  poultry : Bool := false
  energyProvider : Bool := false
  segmentsPerDay : Nat := 0
  exchangeDemandResponse : Bool := false
  deliversCustomerData : Bool := false
  netMetering : Bool := false
  distributionGridManagement : Bool := false
  collectsGridData : Bool := false
  realtimeTwoWay : Bool := false
  realtimeAnalysis : Bool := false
  transmissionKV : Nat := 0
  deriving Repr, ToJson, FromJson

namespace RecoveryAsset
def ordinaryMonths (c : Nat) :=
  if c=0 then 84 else if c≤48 then 36 else if c<120 then 60
  else if c<192 then 84 else if c<240 then 120 else if c<300 then 180 else 240

def residential (x : RecoveryAsset) :=
  let gross := x.grossRent+x.ownerUseRentValue
  x.kind== .building && !x.majorityTransientLodging && gross>0 &&
    x.livingAccommodationRentIncludingOwner≤gross && 5*x.livingAccommodationRentIncludingOwner≥4*gross

def excludedInterior (x : RecoveryAsset) := x.enlargement || x.elevatorEscalator || x.internalFramework
def qip (x : RecoveryAsset) :=
  x.kind== .buildingInterior && x.madeByTaxpayerAfterNonresBuildingService && !x.excludedInterior

def technology (x : RecoveryAsset) :=
  x.kind== .phoneStation || (x.kind== .medicalLab && x.patientCareHighTech) ||
  (!x.partOfOtherEquipment && !x.officeMachine && !x.amusement &&
     ((x.kind== .computer && x.programmableProcessingWithCPU) ||
      (x.kind== .peripheral && x.controlledByComputer)))

def racing (x : RecoveryAsset) := x.kind== .raceComplex &&
  x.placed.year≤2025 && x.paidPublicRacesIn36Months>0 && x.onPermanentSite &&
  (x.complex== .permanentTrack || (x.commonOwnershipWithTrack && x.complex != .transportAdminHotelWarehouse))

def gathering (x : RecoveryAsset) := x.kind== .gatheringLine &&
    (x.fercGathering || x.firstDelivery != .none)

def meterFeatures (x : RecoveryAsset) :=
  x.segmentsPerDay≥24 && x.exchangeDemandResponse && x.deliversCustomerData && x.netMetering

def gridFeatures (x : RecoveryAsset) := x.collectsGridData && x.realtimeTwoWay && x.realtimeAnalysis

def smart (x : RecoveryAsset) :=
  x.energyProvider && (x.classLifeMonths==0 || x.classLifeMonths≥192) &&
    ((x.kind== .meter && x.meterFeatures) ||
     (x.kind== .grid && x.gridFeatures && x.distributionGridManagement))

def specialStructure (x : RecoveryAsset) :=
  x.specialAgriculturalDesignConstructionUse && x.permittedCareOrMaintenanceSpaceOnly &&
  (x.kind== .greenhouse || x.kind== .mushrooms || (x.kind== .livestock && x.housesEquipment))

def newLine (x : RecoveryAsset) := x.original && x.placed.stamp>20050411

/-- Statutory override in months. The second component is the ADS
    period, with zero directing the caller to the general class life. -/
def specialPeriods (x : RecoveryAsset) : Option (Nat × Nat) :=
  let use := fun (ok : Bool) (g a : Nat) => if ok then some (g,a) else none
  match x.kind with
  | .racehorse => use (x.placed.year≤2021 || x.agePastSecondBirthday) 36 0
  | .otherHorse => use x.agePastTwelfthBirthday 36 0
  | .rentToOwn => use (ExpenseLaw.optionYears false x.contract).isSome 36 48
  | .auto | .semiconductor => some (60,60)
  | .phoneSwitch => some (60,114)
  | .computer | .peripheral | .phoneStation | .medicalLab => use x.technology 60 60
  | .research1245 | .ocean48l => some (60,0)
  | .power48l => use (x.capacityKW≤80000) 60 0
  | .newFarmEquipment => use (x.original && x.placed.year≥2018 && !x.grainBinGinFenceLand) 60 120
  | .clean45Y48E => use (x.placed.year≥2025) 60 0
  | .railTrack => some (84,120)
  | .raceComplex => use x.racing 84 0
  | .alaskaPipe => use (ExpenseLaw.pipelineYears {x.pipe with service:=x.placed}).isSome 84 264
  | .gatheringLine => use (x.gathering && x.newLine) 84 168
  | .livestock | .greenhouse | .mushrooms => use x.specialStructure 120 180
  | .treeOrVine => some (120,240)
  | .meter | .grid => use x.smart 120 0
  | .wastewater | .phoneDistribution => some (180,288)
  | .retailFuel1250 | .gasGrading => some (180,240)
  | .saleTransmission1245 => use (x.newLine && x.transmissionKV≥69) 180 360
  | .gasDistribution => use (x.newLine && x.placed.year<2011) 180 420
  | .electricGrading => some (240,300)
  | .railroadGrading => some (600,600)
  | .waterUtility => use (ordinaryMonths x.classLifeMonths==240) 300 600
  | .municipalSewer => some (300,600)
  | .building | .other1250 | .buildingInterior =>
    if x.qip then some (180,240)
    else if x.residential then some (330,if x.placed.year≥2018 then 360 else 480)
    else use (x.classLifeMonths==0 || x.classLifeMonths≥330) 468 480
  | .noLifeReal1245 => use (x.classLifeMonths==0) 84 480
  | _ => none

def gds (x : RecoveryAsset) := (x.specialPeriods.map Prod.fst).getD (ordinaryMonths x.classLifeMonths)

def ads (x : RecoveryAsset) :=
  let a := (x.specialPeriods.map Prod.snd).getD 0
  if a>0 then a else if x.classLifeMonths>0 then x.classLifeMonths else 144

def midMonth (x : RecoveryAsset) := x.gds==330 || x.gds==468 || x.gds==600

def classification (x : RecoveryAsset) : List EstimateLine :=
  let m := x.gds
  let byMonths := fun (n : Nat) => numbers (m==n) n
  let kind := fun k => numbers (x.kind==k && x.specialPeriods.isSome) m
  let noSpecificLife := x.specialPeriods.isNone && x.classLifeMonths==0
  let interior := x.kind== .buildingInterior
  let race := x.kind== .racehorse
  let power := (x.kind== .power48l || x.kind== .ocean48l) && x.specialPeriods.isSome
  [numbers x.placed.valid m,numbers x.specialPeriods.isNone m,byMonths 330,
   metTest (x.kind== .building),baseLine (x.kind== .building && !x.majorityTransientLodging)
     x.livingAccommodationRentIncludingOwner,baseLine (x.kind== .building) (x.grossRent+x.ownerUseRentValue),
   byMonths 468,byMonths 330,metTest (x.classLifeMonths>0 && x.classLifeMonths<330),
   byMonths 36,kind .racehorse,metTest (race && x.placed.year≤2021),
   metTest (race && x.placed.year>2021 && x.agePastSecondBirthday),kind .otherHorse,kind .rentToOwn,
   byMonths 60,kind .auto,kind .semiconductor,kind .phoneSwitch,numbers x.technology 60,kind .research1245,
   metTest power,kind .power48l,kind .ocean48l,kind .newFarmEquipment,kind .clean45Y48E,
   taxLine power "Utility status does not change classification.",
   byMonths 84,kind .railTrack,kind .raceComplex,kind .alaskaPipe,kind .gatheringLine,
   numbers noSpecificLife 84,metTest (x.classLifeMonths==0),metTest x.specialPeriods.isNone,
   byMonths 120,numbers x.specialStructure 120,kind .treeOrVine,kind .meter,kind .grid,
   byMonths 180,kind .wastewater,kind .phoneDistribution,kind .retailFuel1250,kind .gasGrading,
   kind .saleTransmission1245,kind .gasDistribution,numbers x.qip 180,kind .electricGrading,
   kind .railroadGrading,byMonths 300,kind .waterUtility,kind .municipalSewer,
   metTest x.qip,taxLine (interior && x.excludedInterior) "Excluded from qualified improvements.",
   metTest (interior && x.enlargement),metTest (interior && x.elevatorEscalator),
   metTest (interior && x.internalFramework)]

end RecoveryAsset

def livingRent (n : Nat) : RecoveryAsset :=
  {kind:=.building,placed:=⟨2025,3,11⟩,grossRent:=960,ownerUseRentValue:=40,
   livingAccommodationRentIncludingOwner:=n}

theorem dwelling_cutoff_includes_owner_rent :
    (livingRent 799).gds=468 ∧ (livingRent 800).gds=330 ∧
    (livingRent 800).ads=360 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw

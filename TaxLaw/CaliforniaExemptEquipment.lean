import TaxLaw.ExemptionComponents
import TaxLaw.DutyProperty

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open CivicProperty
open California (Date)
namespace EquipmentFormats
deriving instance Repr, ToJson, FromJson for ToolHolding
end EquipmentFormats

structure MuseumVessel where
  lienYear : Nat
  originalRefurbishedWoodenInland : Bool
  builtYear : Nat
  lengthInches : Nat
  builtAndRemainedCalifornia : Bool
  historicalLandmark : Bool
  qualifiedOwnerOperator : Bool
  privateProfit : Bool
  primarilyMaritimeMuseum : Bool
  twentyHourWeeksPriorYear : Nat
  fundraisingOrCharter : Nat
  operatingRevenues : Nat
  netToExemptWork : Bool
  timelyAffidavitAndRequestedProof : Bool
  shipAndOperatingItems : Nat
  deriving Repr, ToJson, FromJson
namespace MuseumVessel
def vessel (v : MuseumVessel) := v.originalRefurbishedWoodenInland && v.lengthInches≥47*12 &&
  v.builtYear≤1910 && v.builtAndRemainedCalifornia && v.historicalLandmark
def regularly (v : MuseumVessel) := openRegularly v.twentyHourWeeksPriorYear
def use (v : MuseumVessel) := v.netToExemptWork && v.fundraisingOrCharter*5≤v.operatingRevenues*2
def exempt (v : MuseumVessel) :=
  if v.lienYear≥2001 && v.vessel && v.qualifiedOwnerOperator && !v.privateProfit &&
    v.primarilyMaritimeMuseum && v.regularly && v.use && v.timelyAffidavitAndRequestedProof
  then v.shipAndOperatingItems else 0
def rows (v : MuseumVessel) : List EstimateLine :=
  [baseLine true v.exempt,metTest v.qualifiedOwnerOperator,metTest (!v.privateProfit),
   metTest (v.primarilyMaritimeMuseum && v.regularly),metTest v.use,metTest v.timelyAffidavitAndRequestedProof,
   metTest (v.vessel && v.regularly),metTest v.vessel,metTest v.regularly]
end MuseumVessel

structure SeaborneContainer where
  mainlyOceanCargo : Bool
  needsRegistration : Bool
  durable : Bool
  avoidsReloading : Bool
  handlesBetweenModes : Bool
  easyToFillAndEmpty : Bool
  cubicFeet : Nat
  value : Nat
  deriving Repr, ToJson, FromJson

namespace SeaborneContainer
def equipment (v : SeaborneContainer) :=
  v.durable && v.avoidsReloading && v.handlesBetweenModes && v.easyToFillAndEmpty && v.cubicFeet≥1000
def exempt (v : SeaborneContainer) := if v.mainlyOceanCargo && !v.needsRegistration && v.equipment then v.value else 0
def rows (v : SeaborneContainer) : List EstimateLine :=
  let t := metTest
  [baseLine true v.exempt,t v.needsRegistration,t v.equipment,t v.durable,t v.avoidsReloading,
   t v.handlesBetweenModes,t v.easyToFillAndEmpty,t (v.cubicFeet≥1000)]
end SeaborneContainer

def employeeToolRows (x : ToolHolding) : List EstimateLine :=
  let t := metTest
  [baseLine true (exemptTools x),t x.requiredAsEmploymentCondition,t x.qualifyingHandHeldWorkToolsOrStorage,
   t (x.ownedBeforeOrPersonallyPaidDuringEmployment && x.suppliedAndOwnedAfterTermination),
   t (x.supervisedEmployee && !x.contractorOrSelfEmployed)]

structure FlightProperty where
  lienDate : Date
  primaryBusinessSpace : Bool
  intendedFlight : Bool
  hasCapacityAfterManufacture : Bool
  exclusivelySpaceOnlyFuel : Bool
  cancelledOrLost : Bool
  evidenceRequested : Bool
  evidenceGiven : Bool
  value : Nat
  affectedJobs : Int
  affectedCompensation : Int
  affectedInvestment : Int
  deriving Repr, ToJson, FromJson

namespace FlightProperty
def period (x : FlightProperty) :=
  x.lienDate.valid && 20140101≤x.lienDate.stamp && x.lienDate.stamp≤20290101
def validUse (x : FlightProperty) :=
  x.primaryBusinessSpace && x.intendedFlight && (x.hasCapacityAfterManufacture || x.exclusivelySpaceOnlyFuel)
def exempt (x : FlightProperty) : Option Nat :=
  if !x.lienDate.valid then none
  else if !(x.period && space x.lienDate.year x.validUse x.cancelledOrLost) then some 0
  else if x.evidenceRequested && !x.evidenceGiven then none else some x.value
def rows (x : FlightProperty) : List EstimateLine :=
  let t := metTest
  [knownDollars x.exempt,t x.validUse,t (x.hasCapacityAfterManufacture || x.exclusivelySpaceOnlyFuel),
   t x.hasCapacityAfterManufacture,t x.exclusivelySpaceOnlyFuel,t x.intendedFlight,
   taxLine x.cancelledOrLost "Cancellation, postponement or loss alone preserves eligibility.",
   t x.period,t (!x.evidenceRequested || x.evidenceGiven),t x.primaryBusinessSpace,numbers true 41,
   taxLine true "Support California space flight activities.",taxLine true "Measure attributed changes.",
   signedLine true x.affectedJobs,signedLine true x.affectedCompensation,signedLine true x.affectedInvestment,
   quarterDate true ⟨2028,1,1⟩ ++ taxLine true "Aggregate and anonymize report.",
   taxLine true "Require specified information from taxpayers and agencies.",
   taxLine true "Protect records received and held by Legislative Analyst.",quarterDate true ⟨2030,7,1⟩]
end FlightProperty

def oldFerry (revenue : Nat) : MuseumVessel :=
  ⟨2025,true,1910,564,true,true,true,false,true,35,revenue,100000,true,true,650000⟩
def oceanCargo : SeaborneContainer := ⟨true,false,true,true,true,true,1000,2500⟩
def toolBox : ToolHolding := ⟨true,false,true,true,true,true,60000⟩
def abandonedFlight (year : Nat) : FlightProperty :=
  ⟨⟨year,1,1⟩,true,true,true,false,true,true,true,7000000,0,0,0⟩
theorem revenue_and_work_tools :
    (oldFerry 40000).exempt=650000 ∧ (oldFerry 40001).exempt=0 ∧
    oceanCargo.exempt=2500 ∧ exemptTools toolBox=50000 := by decide +kernel
theorem exemptions_stop_before_repeal :
    (abandonedFlight 2029).exempt=some 7000000 ∧ (abandonedFlight 2030).exempt=some 0 ∧
    ({abandonedFlight 2029 with evidenceGiven:=false} : FlightProperty).exempt=none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw

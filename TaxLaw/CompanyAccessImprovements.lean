import TaxLaw.CompanyBusinessTests
import TaxLaw.RemovalOrAccessCredit

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ExpenseLaw

structure SafeExit where
  work : Removal
  emergencySystem : Bool
  fireMarshalConformity : Bool
  meetsStricterStateOrLocalStandards : Bool
  compartments : Nat := 0
  fireWallMinutes : Nat := 0
  fireDoorMinutes : Nat := 0
  smallestCompartmentBP : Nat := 0
  damperAndReadyExitEach : Bool := false
  regulationFireAlarm : Bool := false
  existingExitsAndWarningsWhenPractical : Bool := false
  wheelchairEquipmentAndOccupant : Bool := false
  ownPower : Bool := false
  otherAccessExpenseTakenThisYear : Nat := 0
  deriving Repr, ToJson, FromJson

def refugeFloor (x : SafeExit) :=
  x.compartments≥2 && x.fireWallMinutes≥60 && x.fireDoorMinutes≥20 &&
     x.smallestCompartmentBP≥2500 && x.damperAndReadyExitEach

/-- One facility's apportioned cost. For emergency systems, use the
    applicable State Fire Marshal determination, with stricter standards. -/
def accessAllowance (x : SafeExit) : Option RemovalResult := do
  let p := x.work
  if x.emergencySystem && !(x.fireMarshalConformity && x.meetsStricterStateOrLocalStandards) then return ← none
  let q ← removeBarrier true
    (if x.emergencySystem then {p with stateStandard := some true, improvesAccessForDisabledOrElderly := true} else p)
  let now := min q.insteadOfDepreciation (15000-x.otherAccessExpenseTakenThisYear)
  return ⟨q.year,now,q.remainingCapital+(q.insteadOfDepreciation-now)⟩

def accessRows (x : SafeExit) : List Finding :=
  let q := accessAllowance x
  let ins := instructionIf
  [optionalAmount (q.map (·.insteadOfDepreciation)) ++
     reviewIf q.isNone "Check election, ownership, actual use and Government Code §§4450–4451 standards. Use federal standards in their absence.",
   countIf q.isSome x.work.completedYear,
   optionalAmount (q.map (·.remainingCapital)),
   amountIf true x.work.costShare,
   ins x.work.repairRemodelOrEmergencyRefugeActuallyUsed "Intended and actually used by taxpayer or public in taxpayer's business.",
   ins x.work.improvesAccessForDisabledOrElderly "Assists elderly persons or those with the specified disability or functional limitation.",
   amountIf true (15000-x.otherAccessExpenseTakenThisYear),
   ins true "FTB prescribes implementing regulations.",
   ins (x.work.completedYear≥1977) "Effective after 1976.",
   ins (x.emergencySystem && x.fireMarshalConformity) "Meets Fire Marshal safety, reliability, durability and usability standards adopted with Rehabilitation and Aging.",
   ins x.emergencySystem "Stricter local and state standards control.",
   ins x.emergencySystem "Refuge-system list is nonexclusive.",
   ins (x.emergencySystem && refugeFloor x) "Fire-rated separation and doors, smoke dampers, quarter floor minimum and individual egress.",
   ins x.regulationFireAlarm "Compliant fire alarm.",
   ins x.existingExitsAndWarningsWhenPractical "Use existing exits and warnings where practical.",
   ins x.wheelchairEquipmentAndOccupant "Wheelchair, equipment and user accommodated.",
   ins x.ownPower "Independent power."]

def accessibleRoomCA : SafeExit :=
  {work := {renovate 0 with completedYear := 2025}, emergencySystem := false, fireMarshalConformity := false,
   meetsStricterStateOrLocalStandards := true, otherAccessExpenseTakenThisYear := 12000}

theorem annual_access_total :
    (accessAllowance accessibleRoomCA).map (·.insteadOfDepreciation) = some 3000 ∧
    (accessAllowance accessibleRoomCA).map (·.remainingCapital) = some 17000 ∧
    accessAllowance {accessibleRoomCA with emergencySystem := true} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw

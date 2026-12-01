import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalCleanSystems
open Lean StatutoryCheck

open CheckFederalEnergyCosts
open California (Date)
open HouseholdCreditsLaw (ImprovementCosts cleanRate)

inductive Process where | electrochemical | electromechanical | other
  deriving Repr,DecidableEq,ToJson,FromJson

-- A fuel cell is an integrated stack or linear generator assembly
-- with balance-of-plant components. §25D(d)(3) disregards §48(c)(1)(D).
inductive Device where
  | solarElectric
  | solarWater (sunShareBps : Nat) (srccOrStateEndorsed : Bool)
  | fuelCell (linearGenerator : Bool) (watts : Nat) (process : Process) (efficiencyBps : Nat)
  | windTurbine
  | geothermal (groundOrGroundwaterHeatingOrCooling energyStarWhenSpent : Bool)
  | battery (wattHours : Nat)
  | onlyRoofingOrSupport | generatorWithoutQualifiedAssembly
  deriving Repr,ToJson,FromJson

def watts : Device → Nat
  | .fuelCell _ n _ _ => n
  | _ => 0

def technical (main : Bool) (year : Nat) : Device → Bool
  | .solarElectric | .windTurbine => true
  | .solarWater sun cert => cert && sun ≥ 5000
  | .fuelCell linear w kind e =>
    main && w ≥ (if linear then 1000 else 500) && 3000 < e && kind != .other &&
      (2022 < year || (!linear && kind == .electrochemical))
  | .geothermal ground applicableStar => ground && applicableStar
  | .battery n => 3000 ≤ n
  | .onlyRoofingOrSupport | .generatorWithoutQualifiedAssembly => false

def system (d : Device) (principal : Bool) (serviceYear : Nat) : Prop :=
  match d with
  | .solarElectric | .windTurbine => True
  | .solarWater b c => 10000 ≤ 2*b ∧ c
  | .geothermal g e => e ∧ g
  | .battery c => 3 ≤ c/1000
  | .fuelCell linear w kind b =>
    principal ∧ ((linear ∧ 2023 ≤ serviceYear ∧ 1000 ≤ w) ∨ (¬linear ∧ 500 ≤ w)) ∧
    (kind = .electrochemical ∨ (2023 ≤ serviceYear ∧ kind = .electromechanical)) ∧ b > 3000
  | .onlyRoofingOrSupport | .generatorWithoutQualifiedAssembly => False

theorem technology_exact (m : Bool) (y : Nat) (d : Device) :
    technical m y d = true ↔ system d m y := by
  cases d with
  | fuelCell l w k b => cases k <;> simp [technical,system] <;> grind
  | _ => simp [technical,system] <;> grind

theorem fuel_technology_after_2022 :
    technical true 2025 .generatorWithoutQualifiedAssembly = false ∧
    technical true 2025 (.fuelCell false 500 .electromechanical 3100) = true ∧
    technical true 2025 (.fuelCell true 500 .electromechanical 3100) = false ∧
    technical true 2025 (.fuelCell true 1000 .electrochemical 3100) = true := by decide +kernel

structure System where
  kind : Device
  originalEquipment : Bool
  suppliesResidence : Bool
  installed : Date
  service : Date
  firstUseOfNewOrRebuiltStructure : Option Date
  pricesCents : ImprovementCosts
  deriving Repr,ToJson,FromJson

def spent (u : System) := u.firstUseOfNewOrRebuiltStructure.getD u.installed

def reliable (u : System) :=
  u.installed.valid && u.service.valid && (spent u).valid &&
  u.installed.stamp ≤ (spent u).stamp && u.installed.stamp ≤ u.service.stamp &&
  valid u.pricesCents && match u.kind with
    | .solarWater b _ | .fuelCell _ _ _ b => b ≤ 10000
    | _ => true

-- One set of qualified fuel systems per dwelling, filed as one
-- individual or joint return. Other occupants' costs are annual.
structure Home where
  dwelling : Dwelling
  otherJointFuelOutlaysCents : Option Nat
  systems : List System
  deriving Repr,ToJson,FromJson

def reportingDay (h : Home) (u : System) :=
  if 0 < watts u.kind && h.otherJointFuelOutlaysCents.isSome then
    ({year := (spent u).year, month := 12, day := 31} : Date)
  else spent u

def eligible (p : Period) (h : Home) (u : System) :=
  (spent u).year ≤ 2025 && p.includes (reportingDay h u) &&
    residential h.dwelling && u.originalEquipment && u.suppliesResidence &&
    technical (h.dwelling.use == .principal121) u.service.year u.kind

def expenditure (p : Period) (h : Home) (u : System) : Prop :=
  (spent u).year < 2026 ∧ p.first.stamp ≤ (reportingDay h u).stamp ∧
  (reportingDay h u).stamp ≤ p.last.stamp ∧ u.originalEquipment ∧ u.suppliesResidence ∧
  h.dwelling.inUS ∧ h.dwelling.manufacturedHomeMeetsPart3280 ≠ some false ∧
  h.dwelling.use ≠ .notUsedAsResidence ∧
  system u.kind (h.dwelling.use == .principal121) u.service.year

theorem qualifying_expense (p : Period) (h : Home) (u : System) :
    eligible p h u = true ↔ expenditure p h u := by
  simp [eligible,expenditure,Period.includes,residential,technology_exact]
  grind

theorem rate_by_service (y : Nat) :
    cleanRate y = if (2017 ≤ y ∧ y ≤ 2019) ∨ 2022 ≤ y then 30
      else if 2020 ≤ y ∧ y ≤ 2021 then 26 else 0 := by
  simp [cleanRate]
  grind

-- Maximum joint fuel outlay $1,667/500 W, followed separately
-- by the section (b) credit limit of $500/500 W per fuel cell.
def assigned (own pool : Rat) (allWatts : Nat) (others : Option Nat) :=
  match others with
  | none => own
  | some paid =>
    let cap := cents (166700*allWatts) / 500
    let portion := cap * own / (pool + cents paid)
    if portion < own then portion else own

def sharedLimit (own pool : Rat) (allWatts : Nat) (others : Option Nat) :=
  match others with
  | none => own
  | some paid => min own ((cents (166700*allWatts) / 500) * (own / (pool + cents paid)))

theorem allocated_exact (n c : Rat) (w : Nat) (s : Option Nat) :
    assigned n c w s = sharedLimit n c w s := by
  cases s <;> simp [assigned,sharedLimit]
  grind

def amountFor (h : Home) (allFuel : Rat) (capacity : Nat) (u : System) : Rat :=
  let cost := expense u.pricesCents
  let portion := cents (cleanRate u.service.year) / 100
  let size := watts u.kind
  if size == 0 then portion*cost else
    min (cents (size*100)) (portion * assigned cost allFuel capacity h.otherJointFuelOutlaysCents)

def creditPerItem (h : Home) (pool : Rat) (capacity : Nat) (u : System) : Rat :=
  let cost := outlay u.pricesCents
  let percent := cents (cleanRate u.service.year) / 100
  if watts u.kind > 0 then
    min (sharedLimit cost pool capacity h.otherJointFuelOutlaysCents * percent) (cents (100*watts u.kind))
  else cost*percent

theorem item_exact (h : Home) (pool : Rat) (cap : Nat) (u : System) :
    amountFor h pool cap u = creditPerItem h pool cap u := by
  simp only [amountFor,creditPerItem,expenses_exact,allocated_exact,beq_iff_eq,Nat.mul_comm]
  grind

def credit (p : Period) (h : Home) :=
  let items := h.systems.filter (eligible p h)
  let fuel := items.filter (fun u => 0 < watts u.kind)
  let own := (fuel.map (fun u => expense u.pricesCents)).sum
  let capacity := (fuel.map (fun u => watts u.kind)).sum
  (items.map (amountFor h own capacity)).sum

noncomputable def aggregate (p : Period) (h : Home) : Rat := by
  classical
  let items := h.systems.filter (fun u => decide (expenditure p h u))
  let fuel := items.filter (fun u => 0 < watts u.kind)
  let allCapacity := (fuel.map (fun u => watts u.kind)).sum
  let fuelCost := (fuel.map (fun u => outlay u.pricesCents)).sum
  exact (items.map (creditPerItem h fuelCost allCapacity)).sum

theorem credit_exact (p : Period) (h : Home) : credit p h = aggregate p h := by
  classical
  have b : eligible p h = fun u => decide (expenditure p h u) := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp [qualifying_expense]
  have v (cost : Rat) (cap : Nat) : amountFor h cost cap = creditPerItem h cost cap := by
    funext u
    exact item_exact h cost cap u
  simp only [credit,aggregate,b,expenses_exact,v]

end TaxLaw.CheckFederalCleanSystems

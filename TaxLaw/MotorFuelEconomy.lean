import TaxLaw.BusinessCreditOrder
import TaxLaw.CleanProperty

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive MotorSystem where
  | fuelCell | leanBurn | hybrid | alternative
  deriving Repr, DecidableEq, ToJson, FromJson
inductive MotorClass where
  | passenger | truck | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive MotorFuel where
  | cng | lng | lpg | hydrogen | methanolBps (part : Nat) | other
  deriving Repr, DecidableEq, ToJson, FromJson
def oldMotorFuel : MotorFuel → Bool
  | .other => false
  | .methanolBps n => 8500 ≤ n && n ≤ 10000
  | _ => true

/-- Manufacturer and EPA determinations. Weight is GVWR in pounds.
    Only inertiaClass selects the comparison MPG. City MPG is in tenths. -/
structure MotorRatings where
  system : MotorSystem
  group : MotorClass
  gvwr : Nat
  inertiaClass : Nat
  cityTenths : Nat
  recommendedPrice : Nat := 0
  comparisonPrice : Nat := 0
  comparisonCityTenths : Nat := 0
  modelYear : Nat
  bin5AfterEnactment : Bool
  meetsBin8 : Bool := false
  hybridCaliforniaLevEquivalent : Bool := false
  heavyEngineCertified : Bool := false
  rechargeableWithConsumableEngine : Bool := false
  pulsePower : Nat := 0
  storagePeak : Nat := 0
  heatEnginePower : Nat := 0
  soleDriveIsStorage : Bool := false
  directInjection : Bool := false
  excessAir : Bool := false
  oxygenAndOnboardHydrogen : Bool := false
  fuel : MotorFuel := .other
  alternativeOnly : Bool := false
  alternativeShareBps : Nat := 0
  efficientCombinationCertified : Bool := false
  epaApproved : Bool := false
  californiaOrder : Bool := false
  strictestStandardAtApplicableDate : Bool := false
  deriving Repr, ToJson, FromJson

def motorLight (q : MotorRatings) := q.group != .other && q.gvwr ≤ 8500
def toOldEngine (q : MotorRatings) : Marketplace.Engine :=
  match q.system with
  | .fuelCell => .fuelCell
  | .leanBurn => .leanBurn
  | .alternative => .alternative
  | .hybrid => if motorLight q then .lightHybrid else .heavyHybrid

def mpgTable (inertia : Nat) : Option (Nat × Nat) :=
  match inertia with
  | 1500 | 1750 => some (452,394)
  | 2000 => some (396,352)
  | 2250 => some (352,318)
  | 2500 => some (317,290)
  | 2750 => some (288,268)
  | 3000 => some (264,249)
  | 3500 => some (226,218)
  | 4000 => some (198,194)
  | 4500 => some (176,176)
  | 5000 => some (159,161)
  | 5500 => some (144,148)
  | 6000 => some (132,137)
  | 6500 => some (122,128)
  | w => if 7000 ≤ w && w ≤ 8500 then some (113,121) else none
def comparison2002 (q : MotorRatings) :=
  (mpgTable q.inertiaClass).map (fun pair => if q.group == .truck then pair.2 else pair.1)
def baseCity (q : MotorRatings) := (comparison2002 q).getD 0
def economyPercent (q : MotorRatings) := 100*q.cityTenths / baseCity q
def fuelCellPremium (q : MotorRatings) :=
  let pct := economyPercent q
  if !motorLight q || pct < 150 then 0 else min 4000 (1000+500*((pct-150)/25))
def economyBaseAward (q : MotorRatings) := min 2400 (400*((economyPercent q-100)/25))
/-- Subtract before dividing. A fraction of a gallon cannot cross a threshold. -/
def conservationGallons (q : MotorRatings) :=
  1200000 * (q.cityTenths - baseCity q) / (q.cityTenths * baseCity q)
def conservationAward (q : MotorRatings) := min 1000 (250*((conservationGallons q-600)/600))
def fuelCellGross (q : MotorRatings) (placed : Date) :=
  if q.gvwr ≤ 8500 then if placed.year > 2009 then 4000 else 8000
  else if q.gvwr ≤ 14000 then 10000 else if q.gvwr ≤ 26000 then 20000 else 40000
def cleanBin (q : MotorRatings) :=
  q.bin5AfterEnactment || (q.gvwr > 6000 && q.gvwr ≤ 8500 && q.meetsBin8)
def motorPower (q : MotorRatings) :=
  if motorLight q then q.pulsePower+q.heatEnginePower
  else q.storagePeak + if q.soleDriveIsStorage then 0 else q.heatEnginePower
def motorMinPowerPct (q : MotorRatings) :=
  if motorLight q then 4 else if q.gvwr ≤ 14000 then 10 else 15
def powerAvailable (q : MotorRatings) :=
  motorPower q > 0 && 100*q.pulsePower ≥ motorMinPowerPct q*motorPower q
def hybridRatePct (q : MotorRatings) :=
  let pct := 100*q.cityTenths/q.comparisonCityTenths
  if pct ≥ 150 then 40 else if pct ≥ 140 then 30 else if pct ≥ 130 then 20 else 0
def hybridCostLimit (q : MotorRatings) :=
  if q.gvwr ≤ 14000 then 7500 else if q.gvwr ≤ 26000 then 15000 else 30000
def alternativeCostLimit (q : MotorRatings) :=
  if q.gvwr ≤ 8500 then 5000 else if q.gvwr ≤ 14000 then 10000
  else if q.gvwr ≤ 26000 then 25000 else 40000
def incrementalMotor (q : MotorRatings) (cap : Nat) :=
  min cap (q.recommendedPrice-q.comparisonPrice)
def motorCleanAir (q : MotorRatings) := q.epaApproved || q.californiaOrder
def environmentRate (q : MotorRatings) :=
  if motorCleanAir q && q.strictestStandardAtApplicableDate then 80 else 50
def shareRate (q : MotorRatings) :=
  if q.alternativeOnly then 100
  else if q.gvwr ≤ 14000 || !q.efficientCombinationCertified || !motorCleanAir q then 0
  else if q.alternativeShareBps ≥ 9000 then 90 else if q.alternativeShareBps ≥ 7500 then 70 else 0

def motorFactsKnown (q : MotorRatings) :=
  0 < q.gvwr && q.modelYear > 0 && q.alternativeShareBps ≤ 10000 &&
    (q.system == .alternative || !motorLight q || ((comparison2002 q).isSome && q.cityTenths > 0)) &&
    (q.system != .hybrid || motorLight q || (q.gvwr != 8500 &&
      q.pulsePower ≤ q.storagePeak && q.comparisonCityTenths > 0))
def oldPowertrain (q : MotorRatings) : Bool :=
  match q.system with
  | .fuelCell => q.oxygenAndOnboardHydrogen && (q.group == MotorClass.other || q.bin5AfterEnactment)
  | .leanBurn => motorLight q && q.excessAir && q.directInjection && economyPercent q ≥ 125 &&
     (q.modelYear < 2004 || cleanBin q)
  | .hybrid => q.rechargeableWithConsumableEngine && powerAvailable q &&
     (if motorLight q then q.epaApproved && q.hybridCaliforniaLevEquivalent && cleanBin q
      else q.gvwr > 8500 && q.heavyEngineCertified)
  | .alternative => oldMotorFuel q.fuel && shareRate q > 0

def motorSchedule (q : MotorRatings) (placed : Date) :=
  match q.system with
  | .fuelCell => fuelCellGross q placed+fuelCellPremium q
  | .leanBurn => economyBaseAward q+conservationAward q
  | .hybrid => if motorLight q then economyBaseAward q+conservationAward q
     else DRD.ratio (hybridRatePct q) 100 (incrementalMotor q (hybridCostLimit q))
  | .alternative =>
     DRD.ratio (environmentRate q*shareRate q) 10000 (incrementalMotor q (alternativeCostLimit q))

def phasedModel (q : MotorRatings) :=
  q.system == .leanBurn || (q.system == .hybrid && motorLight q)
def motorQuarter (d : Date) := d.year*4+(d.month-1)/3
def remainingModelPct (d : Date) (sixtyThousand : Option Date) :=
  match sixtyThousand with
  | none => 100
  | some crossed =>
    let elapsed := motorQuarter d - motorQuarter crossed
    if elapsed < 2 then 100 else if elapsed < 4 then 50 else if elapsed < 6 then 25 else 0

theorem motor_after_last_quarter (d c : Date) (late : motorQuarter d ≥ motorQuarter c+6) :
    remainingModelPct d (some c) = 0 := by
  unfold remainingModelPct
  simp [show ¬motorQuarter d - motorQuarter c < 2 by omega,
        show ¬motorQuarter d - motorQuarter c < 4 by omega,
        show ¬motorQuarter d - motorQuarter c < 6 by omega]
end TaxLaw.BusinessCreditsLaw

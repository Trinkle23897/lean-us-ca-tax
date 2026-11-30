import TaxLaw.ReadingEveryParagraph
import TaxLaw.AssistanceForVehicleBuyer
import TaxLaw.CleanProperty
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Marketplace (Fleet eligibleFleet vehicleGrant)

inductive ComparablePrice where
 | purchase (actual comparable : Nat) (sizeAndUseComparable solelyGasOrDiesel : Bool)
 | safeHarbor (applicableDOEAmount : Nat) (methodClassModelYearAndDateApproved : Bool)
 deriving Repr,FromJson,ToJson

def incremental45W : ComparablePrice → Option Nat
 | .purchase price comparison true true => some (price-comparison)
 | .safeHarbor cost true => some cost
 | _ => none

structure DeliveryTruck where
  dates : PersonalCredit.CarDates
  vehicle : VehicleSpecifications
  mobileMachinery4053 : Bool
  exempt168h2AiIiOrIv : Bool
  subjectToLease : Bool
  depreciable : Bool
  boughtForUseOrLeaseNotResale : Bool
  alreadyAllowed30D : Bool
  noOtherCreditAndNotOptedOut : Bool
  excludedProperty50b1 : Bool
  vinOnReturn : Bool
  gasDieselEngine : Bool
  basisNetOfSection179 : Nat
  comparison : ComparablePrice
  deriving Repr,ToJson,FromJson

def exemptNotLeased (h : DeliveryTruck) := h.exempt168h2AiIiOrIv && !h.subjectToLease
def roadTruck (h : DeliveryTruck) := h.vehicle.vehicleTitleIICleanAir && h.vehicle.publiclyDrivenNotRail
def qualifiesDrive (h : DeliveryTruck) :=
   h.vehicle.significantBatteryDrive && h.vehicle.externallyRechargeable &&
     h.vehicle.usableFromFullChargeWh ≥ (if h.vehicle.ratedPounds<14000 then 7000 else 15000)
def fuelMotor (h : DeliveryTruck) := roadVehicle h.vehicle && poweredByCell h.vehicle

def taxFleet (h : DeliveryTruck) : Option Fleet := do
  let cost ← incremental45W h.comparison
  let x := h.vehicle
  if !carChronology h.dates || x.ratedPounds==0 then none
  let underlying := (roadTruck h || h.mobileMachinery4053) && maker8936 x &&
       h.boughtForUseOrLeaseNotResale && !h.excludedProperty50b1 &&
       h.noOtherCreditAndNotOptedOut && h.vinOnReturn &&
       x.compliantEmissionsAndApplicableStateRules && x.compliesWithFederalSafety
  return ⟨acquired h.dates,h.dates.delivery,h.alreadyAllowed30D,underlying,
       h.depreciable || exemptNotLeased h,fuelMotor h,
       (if qualifiesDrive h then x.usableFromFullChargeWh else 0),h.gasDieselEngine,
       x.ratedPounds,h.basisNetOfSection179,cost⟩

def amount45W (x : DeliveryTruck) := (taxFleet x).map vehicleGrant

inductive Commercial where
 | fleetCredit (truck : DeliveryTruck)
 deriving Repr,ToJson,FromJson

def truckPlan : Commercial → Plan VehicleLawEffect
 | .fleetCredit t =>
  let cost := incremental45W t.comparison
  let value := amount45W t
  let eligible := (taxFleet t).any eligibleFleet
  let small := t.vehicle.ratedPounds < 14000
  let amount := clause value.isSome False (VehicleLawEffect.dollars (value.getD 0))
  let test := fun (b : Bool) => clause True False (VehicleLawEffect.passes b)
  ⟨"US:45W",[
    [amount,clause value.isNone False .review,
     clause eligible False (.instruction "Aggregate §38 credits for all such vehicles in placement year.")],
    [amount],
    [clause True False (.percentage (if t.gasDieselEngine then 15 else 30))],
    [clause cost.isSome False (.dollars (cost.getD 0))],
    [clause True False (.instruction "Use positive price difference or approved incremental-cost guidance.")],
    [test cost.isSome],
    [clause True False (.dollars (if small then 7500 else 40000))],
    [clause small False (.dollars 7500)],
    [clause (¬small) False (.dollars 40000)],
    [test eligible],
    [test (maker8936 t.vehicle && t.boughtForUseOrLeaseNotResale)],
    [test (roadTruck t || t.mobileMachinery4053)],
    [test (roadTruck t)],
    [test t.mobileMachinery4053],
    [test (qualifiesDrive t || fuelMotor t)],
    [test (qualifiesDrive t),clause True False (.wattHours (if small then 7000 else 15000))],
    [test (fuelMotor t)],
    [clause (¬t.depreciable) (exemptNotLeased t) (.dollars 0)],
    [clause eligible False (.instruction "Reduce basis and overlapping deductions. Apply §30D(f) enforcement rules except MAGI and MSRP limits.")],
    [test (exemptNotLeased t)],
    [clause t.alreadyAllowed30D False (.dollars 0)],
    [clause (¬t.vinOnReturn) False (.dollars 0)],
    [clause True False (.instruction "Secretary prescribes necessary guidance including comparable cost.")],
    [clause ((acquired t.dates).stamp>20250930) False (.dollars 0)]]⟩

def largeVehicle (weight wh : Nat) : DeliveryTruck :=
  ⟨(factoryOrder false).dates,{batteryVehicle with ratedPounds:=weight,usableFromFullChargeWh:=wh},
    false,false,false,true,true,false,true,false,true,false,160000,.purchase 160000 100000 true true⟩

theorem cliff_in_rating :
   amount45W (largeVehicle 13999 14999)=some 7500 ∧
   amount45W (largeVehicle 14000 14999)=some 0 ∧
   amount45W (largeVehicle 14000 15000)=some 40000 := by decide +kernel

theorem incompatible_credits (t : DeliveryTruck) (prior : t.alreadyAllowed30D) (given : amount45W t=some v) :
    v=0 := by
  simp only [amount45W,Option.map_eq_some_iff] at given
  obtain ⟨r,found,result⟩ := given
  have received : r.received30D := by
    cases amount : incremental45W t.comparison with
    | none => simp [taxFleet,amount] at found
    | some price =>
      simp [taxFleet,amount] at found
      grind
  simp [vehicleGrant,eligibleFleet,received] at result
  exact result.symm


abbrev CommercialOutcome := Judgments VehicleLawEffect
abbrev companyEVRule := readPlan truckPlan

theorem companyEV_cases (k : String) (x : Commercial) (v : CommercialOutcome) :
    resolve (companyEVRule k) x=some v ↔ permits (companyEVRule k) x v :=
  prescribed_effect (companyEVRule k) x v
end TaxLaw.HouseholdCreditsLaw

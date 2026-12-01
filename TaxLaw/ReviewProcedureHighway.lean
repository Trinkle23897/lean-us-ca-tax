import TaxLaw.ReviewProcedureCommon
import TaxLaw.HighwayUseLevies

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw

inductive PermitTerm where
  | days (totalDays : Nat) | months (totalMonths : Nat)
  deriving Repr, ToJson, FromJson

def disregardedPermit : PermitTerm → Bool
  | .days d => d ≤ 60
  | .months m => m ≤ 2

structure RoadWeight where
  period : HighwayPeriod
  busSeatsIncludingDriver : Option Nat
  specificGrossOrCombinedDeclarations : List Nat
  highestRegistrationCategory : Option (Nat × Nat)
  -- Special travel authorizations under §41.4482(b)-1(b), aggregated
  -- over the tax year as directed by Form 2290.
  specialTravelPermits : Option (PermitTerm × Nat)
  deriving Repr, ToJson, FromJson

def registeredWeight (x : RoadWeight) : Option Nat := do
  let v := x.period.vehicle
  guard (v.equippedVehicle > 0 && x.busSeatsIncludingDriver.all (· > 0))
  let measured := v.equippedVehicle + v.equippedNormalTrailer +
    (x.busSeatsIncludingDriver.map (150 * ·)).getD v.maximumCustomaryLoad
  let temporary := x.specialTravelPermits.filter (fun (term,_) => !disregardedPermit term)
  let specific := x.specificGrossOrCombinedDeclarations ++ (temporary.map Prod.snd).toList
  if !specific.isEmpty then
    guard (specific.all (· > 0))
    return specific.foldl max measured
  if let some (lo,hi) := x.highestRegistrationCategory then
    guard (lo ≤ hi && measured ≤ hi)
    return max measured lo
  return measured

def registeredRoad (x : RoadWeight) : Option HighwayPeriod := do
  let w ← registeredWeight x
  let v := x.period.vehicle
  let q := {x.period with vehicle := {v with maximumCustomaryLoad := w-(v.equippedVehicle+v.equippedNormalTrailer)}}
  guard (q.firstMonthFromJuly ≤ period4482 q && (settledRoad q).isSome)
  return q

def registeredTax (x : RoadWeight) : Findings :=
  match registeredRoad x with
  | none => [showIf true (.missing "Reconcile weight declarations, highest category, seating capacity and dates of use.")]
  | some q =>
    [showIf true (.units "taxable gross weight, pounds" (SpecialExcise.pounds q.vehicle)),
     showIf true (.units "tax before any suspension, cents" (partialRoadTax q))]

def registeredTruck : RoadWeight := ⟨soldTruck,none,[80000],none,some (.days 60,99000)⟩
def weightRule := ReviewEvidence.rule registeredTax registeredTruck

theorem category_and_temporary_permit :
    registeredWeight registeredTruck = some 80000 ∧
    registeredWeight {registeredTruck with specialTravelPermits := some (.days 61,99000)} = some 99000 ∧
    registeredWeight {registeredTruck with
      specificGrossOrCombinedDeclarations := [], highestRegistrationCategory := some (77000,78000)} = none ∧
    registeredWeight {registeredTruck with
      specificGrossOrCombinedDeclarations := [], busSeatsIncludingDriver := some 50} = some 40000 := by
  decide +kernel

-- Farming-use mileage includes qualifying off-highway trips. The
-- ceiling for suspension counts only use on public U.S. highways.
structure FarmUse where
  registeredForFarmingAllPeriod : Bool
  allMiles : Nat
  farmCommodityTransportOrProductionMiles : Nat
  deriving Repr, ToJson, FromJson

def farmLimit (x : FarmUse) :=
  if x.registeredForFarmingAllPeriod && 2*x.farmCommodityTransportOrProductionMiles > x.allMiles then 7500 else 5000

structure MileageReturn where
  weight : RoadWeight
  forecast : FarmUse
  completeUse : Option FarmUse
  forecastFurnishedOnFirst2290 : Bool
  deriving Repr, ToJson, FromJson

def milesConsistent (x : FarmUse) (highway : Nat) :=
  x.farmCommodityTransportOrProductionMiles ≤ x.allMiles && highway ≤ x.allMiles

def suspensions (x : MileageReturn) : Option (Bool × Bool) := do
  let q ← registeredRoad x.weight
  let v := taxableRoadVehicle q
  guard (milesConsistent x.forecast v.reasonableMilesExpected)
  let forecast := {v with
    furnishedRequiredForecast := v.furnishedRequiredForecast && x.forecastFurnishedOnFirst2290,
    qualifyingAg := farmLimit x.forecast == 7500}
  return (SpecialExcise.hold true forecast,SpecialExcise.hold false forecast)

def mileageEvidence (x : MileageReturn) : Findings :=
  match registeredRoad x.weight, suspensions x with
  | some q, some (strict,reg) =>
    let tax := partialRoadTax q
    let actual := x.completeUse.filter (fun f => milesConsistent f q.vehicle.actual)
    let within := actual.any (fun f => q.vehicle.actual ≤ farmLimit f)
    let transferred := q.endWithoutReUse.any (fun e => e.1 == .sale)
    let full := !transferred && within && q.vehicle.endInformationFurnishedOrWaived
    [showIf true (.finding "Initial suspension under the literal statutory forecast test" strict),
     showIf true (.finding "Initial suspension under Treas. Reg. §41.4483-3(a) and Form 2290" reg),
     showIf (strict != reg) (.reference "Exactly at the limit, the regulation and instructions allow suspension. Section 4483(d)(1)(A) says less than."),
     showIf (x.completeUse.isSome && actual.isNone) (.missing "Complete public-highway and farming mileage."),
     showIf (reg && actual.isSome && !within) (.duty "Suspension ends upon exceeding the limit. Report and pay the applicable highway tax."),
     showIf (tax > 0 && reg && full) (.right "End-of-period exemption under §41.4483-3(c). Verify the mileage on the first Form 2290 of the next period."),
     showIf (tax > 0 && q.actualPaidCents ≥ tax && full) (.right "Credit or refund under §4483(d)(3), without interest."),
     showIf transferred (.reference "For a transferred vehicle apply §4483(d)(4) and §41.4483-3(e).")]
  | _,_ => [showIf true (.missing "Gross weight, taxable period and reasonable public-highway forecast.")]

def boundaryMiles : MileageReturn :=
  ⟨⟨limitedRoadUse,none,[],none,none⟩,⟨false,5000,0⟩,some ⟨false,5000,0⟩,true⟩
def mileageRule := ReviewEvidence.rule mileageEvidence boundaryMiles
theorem regulatory_and_statutory_suspension :
    suspensions boundaryMiles = some (false,true) ∧
    suspensions {boundaryMiles with forecastFurnishedOnFirst2290 := false} = some (false,false) ∧
    suspensions {boundaryMiles with forecast := ⟨true,6000,3000⟩} = some (false,true) ∧
    suspensions {boundaryMiles with forecast := ⟨true,6000,3001⟩} = some (true,true) ∧
    suspensions {boundaryMiles with forecast := ⟨true,4999,3001⟩} = none := by decide +kernel
end TaxLaw.ReviewProcedure

import TaxLaw.LocalAppraiser
namespace TaxLaw.AssetSitus
open SourceReading Procedure Merchants Lean
structure Allocated where
 numerator : Nat
 denominator : Nat
 assignedCents : Nat
 deriving Repr,ToJson,DecidableEq
def portion (value n d : Nat) : Allocated :=
 ⟨n,d,(200*value*n+d)/(2*d)⟩
structure OldSchedule where
 fiscalStart : Nat
 caPostEntryInAirHours : Nat
 caPostEntryGroundStays : List Nat
 totalHours : Nat
 caArriveDepart : Nat
 totalArriveDepart : Nat
 fullDollars : Nat
def stop (year h : Nat) := if year≥1983 && h≥720 then 168 else h
def representative (q : OldSchedule) : Option Allocated := do
 guard (q.fiscalStart<2020 && q.totalHours>0 && q.totalArriveDepart>0)
 let ca := q.caPostEntryInAirHours+(q.caPostEntryGroundStays.map (stop q.fiscalStart)).sum
 guard (ca≤q.totalHours && q.caArriveDepart≤q.totalArriveDepart)
 return portion q.fullDollars (3*ca*q.totalArriveDepart+q.caArriveDepart*q.totalHours)
   (4*q.totalArriveDepart*q.totalHours)
theorem prior_disabled (x : OldSchedule) (h : x.fiscalStart ≥ 2020) :
 representative x = none := by simp [representative,guard,show ¬x.fiscalStart<2020 by omega]
structure Leg where
 airportShareOfStandardTimeHalfMinutes : Nat
 departuresEachWayCountedOnce : Nat
 deriving Repr,ToJson,FromJson
def totalAir (f : List Leg) :=
 (f.map (fun x => x.airportShareOfStandardTimeHalfMinutes * x.departuresEachWayCountedOnce)).sum
structure Airport where
 fiscalStart : Nat
 certifiedOrScheduledTaxi : Bool
 regularContactAndFederalPermission : Bool
 priorCalendarFleetAndRouteRecordsConfirmed : Bool
 flightsAfterEntry : List Leg
 groundMinutesAfterEntry : Nat
 heavyMaintenanceClaimedMinutes : Nat
 withdrawnAndSubstantiated : Option Bool
 fleetWorldwideMinutes : Nat
 valueDollars : Nat
 deriving Repr,ToJson,FromJson
def netTime (q : Airport) :=
 let less := if q.withdrawnAndSubstantiated == some true then q.heavyMaintenanceClaimedMinutes else 0
 totalAir q.flightsAfterEntry+2*(q.groundMinutesAfterEntry-less)
def annualFlight (x : Airport) : Except String Allocated :=
 if x.fiscalStart≥2020 && x.certifiedOrScheduledTaxi && x.regularContactAndFederalPermission &&
  x.priorCalendarFleetAndRouteRecordsConfirmed && x.fleetWorldwideMinutes>0 &&
  (x.heavyMaintenanceClaimedMinutes==0 || x.withdrawnAndSubstantiated.isSome) &&
  x.heavyMaintenanceClaimedMinutes≤x.groundMinutesAfterEntry &&
  totalAir x.flightsAfterEntry+2*x.groundMinutesAfterEntry≤2*x.fleetWorldwideMinutes then
 .ok (portion x.valueDollars (netTime x) (2*x.fleetWorldwideMinutes))
 else .error "核对财年、征税权、上一历年机队总时间、航线标准时间、投入服务日期和维护证明"
theorem repair_only_if_supported (x : Airport) (n : Nat)
 (h : x.withdrawnAndSubstantiated = some false) :
 netTime {x with heavyMaintenanceClaimedMinutes:=n}=netTime x := by simp [netTime,h]
-- 2025 LTA 004 page 3. Arcata-Eureka to Portland, jet. Synthetic
-- counts in both directions and gross ground time in leap year 2024.
def acv (withdrawn : Bool) : Airport :=
 ⟨2025,true,true,true,[⟨24,200⟩],15600,7200,some withdrawn,366*24*60,26352000⟩
def localAudit (years counties : Nat) := years==4 && counties≥1 && counties≤3
def faa : Article "CA:1150" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (coveredAirCarrier,statutoryAirTransportation,effectiveFAA) := q
    coveredAirCarrier && statutoryAirTransportation && effectiveFAA)⟩
def regularPresence : Article "CA:1151" :=
  ⟨direct (fun x : Airport => x.certifiedOrScheduledTaxi && x.fiscalStart≥2020) annualFlight⟩
def oldWay : Article "CA:1152" :=
  ⟨direct (fun x : OldSchedule => x.fiscalStart<2020) representative⟩
def hoursOnly : Article "CA:1152" :=
  ⟨direct (fun x : Airport => x.fiscalStart≥2020) annualFlight⟩
def centralAudit : Article "CA:1153.5" :=
  ⟨onFacts (fun q : Nat × Nat × Bool =>
    let (years,counties,allCaPersonalAndFixtures) := q
    localAudit years counties && allCaPersonalAndFixtures)⟩
def taxi : Article "CA:1154" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool =>
    let (economicAuthority,fleetMaxSeats,fleetMaxPounds,scheduled) := q
    if economicAuthority && fleetMaxSeats≤60 && fleetMaxPounds≤18000 then some (if scheduled then "allocate §1152" else "habitual county") else none)⟩
def contact : Article "CA:1155" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (sufficientRegularity,federalAllows) := q
    sufficientRegularity && federalAllows)⟩
def federalLimit : Article "CA:1156" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (otherwiseTaxable,federalAllows) := q
    otherwiseTaxable && federalAllows)⟩
def adoption : Article "CA:1157" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (consultedCAAAndCarriers,emergencyProcedure,implementingFormsAndInstructions) := q
    consultedCAAAndCarriers && emergencyProcedure && implementingFormsAndInstructions)⟩
end TaxLaw.AssetSitus

import TaxLaw.CaliforniaCentralAssessment
import TaxLaw.FinancePopulationBasis
import TaxLaw.CountyAircraftAndHorses
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure CarrierAuthority where
  inAirTransportation : Bool
  federalPermit : Bool
  dotEconomicAuthority : Bool
  maximumSeats : Nat
  maximumPayloadPounds : Nat
  scheduled : Bool
  regularContactEntitled : Bool
  deriving Repr, ToJson, FromJson
def isAirTaxi (c : CarrierAuthority) :=
  c.inAirTransportation && c.dotEconomicAuthority && c.maximumSeats≤60 && c.maximumPayloadPounds≤18000
def allocateCarrier (c : CarrierAuthority) :=
  c.regularContactEntitled && (if isAirTaxi c then c.scheduled else c.inAirTransportation && c.federalPermit)
inductive FlightShare where
  | betweenEntitledAgencies | boundaryToFirstOrLast | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure StandardFlight where
  route : FlightShare
  californiaFlightAndTaxiMinutes : Nat
  departuresBothDirections : Nat
  beforeRevenueService : Nat
  deriving Repr, ToJson, FromJson
def legAtAirport (x : StandardFlight) : AssetSitus.Leg :=
  let n := match x.route with | .betweenEntitledAgencies => 1 | .boundaryToFirstOrLast => 2 | .other => 0
  ⟨n*x.californiaFlightAndTaxiMinutes,x.departuresBothDirections-x.beforeRevenueService⟩
structure PreviousFleet where
  year : Nat
  carrier : CarrierAuthority
  representativePeriod : Bool
  airborneHoursAfterEntry : Nat
  groundStaysHoursAfterEntry : List Nat
  totalHours : Nat
  arrivalsAndDeparturesHere : Nat
  totalArrivalsAndDepartures : Nat
  valueDollars : Nat
  deriving Repr, ToJson, FromJson
def previousShare (x : PreviousFleet) : Option AssetSitus.Allocated :=
  if x.representativePeriod && allocateCarrier x.carrier then
    AssetSitus.representative ⟨x.year,x.airborneHoursAfterEntry,x.groundStaysHoursAfterEntry,
      x.totalHours,x.arrivalsAndDeparturesHere,x.totalArrivalsAndDepartures,x.valueDollars⟩
  else none
def previousFleetRows (src : String) (x : PreviousFleet) : Plan RegionalEffect :=
  let share := previousShare x
  let ok := share.isSome
  let q := share.getD ⟨0,1,0⟩
  let here := x.airborneHoursAfterEntry+(x.groundStaysHoursAfterEntry.map (AssetSitus.stop x.year)).sum
  ⟨src,[regionalRow (x.year<2020) "Representative period for earlier fiscal years." ++
      seek (x.year<2020 && allocateCarrier x.carrier && !ok) "Verify total and local representative time and movements.",
    exactPercent ok ((75 : Rat)*here/x.totalHours),exactPercent ok ((25 : Rat)*x.arrivalsAndDeparturesHere/x.totalArrivalsAndDepartures),
    regionalRow (ok && x.year≥1983) "Count 168 hours of each continuous ground stay of at least 720 hours.",
    exactPercent ok ((100 : Rat)*q.numerator/q.denominator),
    measured ok ((100 : Rat)*x.valueDollars*q.numerator/q.denominator) ++ regionalRow ok "Apply assessment ratio to allocated value.",
    regionalRow (x.year≥2020) "Version inoperative."]⟩
structure AirportService where
  carrier : CarrierAuthority
  fiscalYear : Nat
  latestBoeTableCompletePriorYear : Bool
  routes : List StandardFlight
  groundAfterEntry : Nat
  heavyMaintenanceWithdrawn : Nat
  identifiedAndDocumented : Bool
  worldwideFleetMinutes : Nat
  wholeFleetDollars : Nat
  deriving Repr, ToJson, FromJson
def serviceAtAirport (p : AirportService) : AssetSitus.Airport :=
  let checked := p.routes.all (fun l => l.route != .other && l.beforeRevenueService≤l.departuresBothDirections)
  ⟨p.fiscalYear,allocateCarrier p.carrier,p.carrier.regularContactEntitled,
    p.latestBoeTableCompletePriorYear && checked,p.routes.map legAtAirport,p.groundAfterEntry,
    p.heavyMaintenanceWithdrawn,some p.identifiedAndDocumented,p.worldwideFleetMinutes,p.wholeFleetDollars⟩
def airportServiceRows (src : String) (x : AirportService) : Plan RegionalEffect :=
  let p := serviceAtAirport x
  let q := (AssetSitus.annualFlight p).toOption
  let ok := q.isSome
  let taxi := isAirTaxi x.carrier
  let current := x.fiscalYear≥2020
  let allocated := measured ok ((100 : Rat)*p.valueDollars*(AssetSitus.netTime p)/(2*p.fleetWorldwideMinutes))
  match src with
  | "1154" =>
    ⟨src,[parcelTest taxi,
      regionalRow (taxi && x.carrier.scheduled) "Use 1152 allocation outside Part 10." ++
        measured (ok && taxi && x.carrier.scheduled) ((100 : Rat)*p.valueDollars*(AssetSitus.netTime p)/(2*p.fleetWorldwideMinutes)),
      regionalRow (taxi && !x.carrier.scheduled) "Assess in habitual county like personal property. Use unsecured roll rate and treatment."]⟩
  | "1155" =>
    let here := p.regularContactAndFederalPermission && p.certifiedOrScheduledTaxi
    let route := fun k => here && x.routes.any (fun l => l.route == k)
    ⟨src,[regionalRow here "Local 404 situs under regular physical contact and federal law.",
      exactPercent (route .betweenEntitledAgencies) 50,exactPercent (route .boundaryToFirstOrLast) 100]⟩
  | "1157" => ⟨src,[regionalRow current "BOE consults assessors and commercial carriers, issues emergency regulations, instructions and forms.",
      regionalRow current "Apply Government Code 11340 et seq. OAL treats emergency necessity as established."]⟩
  | _ =>
    let share := fun (halfMinutes : Nat) => exactPercent ok ((50 : Rat)*halfMinutes/p.fleetWorldwideMinutes)
    let air := AssetSitus.totalAir p.flightsAfterEntry
    ⟨src,[parcelTest current ++ seek (current && allocateCarrier x.carrier && !ok) "Verify standard route times, prior-year data and maintenance.",
      startsOn current ⟨x.fiscalYear-1,1,1⟩ ++ dueOn current ⟨x.fiscalYear-1,12,31⟩ ++ share (AssetSitus.netTime p),
      share air,regionalRow current "Report ground by fleet and airport. Exclude documented heavy withdrawal only." ++
        share (AssetSitus.netTime p-air),allocated,
      regionalRow current "Exclude all air and ground time before first revenue service with current lien-date carrier.",
      startsOn true ⟨2020,1,1⟩]⟩
def routeExample : AirportService :=
  ⟨⟨true,true,true,60,18000,true,true⟩,2025,true,
    [⟨.betweenEntitledAgencies,85,340,6⟩,⟨.boundaryToFirstOrLast,24,200,4⟩],146000,2400,true,527040,14000000⟩
def earlierCarrier : PreviousFleet := ⟨2019,routeExample.carrier,true,650,[719,720],8760,720,3000,14000000⟩
theorem rollover_and_maintenance :
    (previousShare {earlierCarrier with year := 2020}).isNone = true ∧
    AssetSitus.netTime (serviceAtAirport {routeExample with identifiedAndDocumented := false}) =
      AssetSitus.netTime (serviceAtAirport routeExample) + 4800 ∧
    isAirTaxi {routeExample.carrier with maximumSeats := 61} = false := by decide +kernel

structure AircraftCoordination where
  year : Nat
  commercialCertificatedInState : Bool
  designated : Option Date
  originalYear : Nat
  bothWaive : Bool
  localSitus : Bool
  yearsBetweenAudits : Nat
  counties : Nat
  fullScope : Bool
  concernsResolvedEachCounty : Bool
  deriving Repr, ToJson, FromJson
def firstAfterDesignation (d : Date) (m : Nat) :=
  if d.stamp < d.year*10000+m*100+15 then Date.mk d.year m 15 else Date.mk (d.year+1) m 15
def carrierCoordinationRows (src : String) (x : AircraftCoordination) : Plan RegionalEffect :=
  let b := x.year≥2020 && x.commercialCertificatedInState
  let lead := b && x.designated.isSome
  let act := regionalRow lead
  let change := x.year>x.originalYear && (x.year-x.originalYear)%3 == 0 && !x.bothWaive
  let audit := b && AssetSitus.localAudit x.yearsBetweenAudits x.counties && x.fullScope
  ⟨src,[regionalRow b "Aircraft advisory subcommittee solicits carrier input.",dueOn b ⟨x.year,3,1⟩,
    regionalRow (b && change) "Redesignate lead county.",act "Lead assessor for designated carrier.",
    act "Compute unallocated aircraft values.",act "Electronically transmit to situs assessors.",
    act "Receive 441(m) statement.",act "Receive and electronically distribute flight data.",act "Lead centralized audit.",
    act "Notify assigned carrier in writing." ++ deadlineOptionRow lead (x.designated.map (fun d => firstAfterDesignation d 3)),
    regionalRow (b && x.localSitus) "Local assessor responsible for assessment, 1152 allocation and enrollment. May consult lead by make, model and series.",
    act "Apply rule 322 and sections 408, 451, 1606.",
    regionalRow b "Central audit every four years. Subcommittee selects one to three counties for all California personal property and fixtures." ++
      regionalRow audit "Deemed audit on behalf of each 469 county.",
    regionalRow b "Audit team has both duties.",regionalRow b "Coordinate all carrier and county aircraft inquiries.",
    regionalRow (b && !x.concernsResolvedEachCounty) "Resolve all county aircraft and parts valuation issues before finalizing."]⟩
end TaxLaw.StateProcedureLaw

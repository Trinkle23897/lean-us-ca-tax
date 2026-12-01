import TaxLaw.ReviewProcedureCommon
import TaxLaw.AirTransportLevies

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw
open California (Date)

-- §4261(e)(4)(C) dates the ordinary event to the beginning of each
-- domestic segment. Subparagraph (D) uses the earlier year of advance payment.
def segmentCents (paid begins : Date) : Option Nat := do
  guard (paid.valid && begins.valid && begins.stamp < 20281001 && paid.stamp < 20281001)
  let year := min paid.year begins.year
  guard (year ≥ 2024)
  [500,520,530,550][year-2024]?

structure SegmentPayment where
  trip : AirPayment
  paid : Date
  begins : List Date
  deriving Repr, ToJson, FromJson

def indexedSegments (x : SegmentPayment) : Option Nat := do
  let t := x.trip
  let tax ← priceAir t
  guard (x.paid.valid && x.begins.all Date.valid && x.begins.length == t.domesticSegments.length)
  if tax.transport.segmentsCents == 0 then return 0
  let prices ← (t.domesticSegments.zip x.begins).mapM fun (leg,day) =>
    if ruralLeg leg then some 0 else segmentCents x.paid day
  return t.passengers * prices.sum

def segmentTerms (x : SegmentPayment) : Findings :=
  [showIf true (match indexedSegments x with
    | some tax => .units "domestic segment tax for all passengers, cents" tax
    | none => .missing "Valid payment date, departure of each as-purchased domestic segment, and published rates during the levy period."),
   showIf (x.begins.any (fun d => d.valid && x.paid.valid && x.paid.year < d.year))
     (.reference "For a segment prepaid in an earlier calendar year, §4261 uses the rate for that payment year.")]

def advanceFare : SegmentPayment := ⟨offshoreLeg,⟨2025,12,31⟩,[⟨2026,1,1⟩]⟩
def segmentRule := ReviewEvidence.rule segmentTerms advanceFare

theorem departure_year_and_prepaid_fare :
    indexedSegments advanceFare = some 520 ∧
    indexedSegments {advanceFare with paid := ⟨2026,1,1⟩} = some 530 ∧
    indexedSegments {advanceFare with begins := []} = none ∧
    segmentCents ⟨2027,2,1⟩ ⟨2026,12,31⟩ = some 530 := by decide +kernel

-- Separately charged amounts on the same itinerary, in whole dollars
-- as in AirPayment. The allocations identify portions, never extra
-- passenger segments. Exclude amounts already in the original fare.
structure FlightExtra where
  passenger : Nat
  domesticPassengerPortion : Nat
  offshorePassengerPortion : Nat
  freight : Nat
  offshoreFreightPortion : Nat
  deriving Repr, ToJson, FromJson

def addFlightCharge (q : AirPayment) (x : FlightExtra) : Option AirPayment := do
  guard (x.domesticPassengerPortion ≤ x.passenger && x.offshorePassengerPortion ≤ x.passenger &&
    x.offshoreFreightPortion ≤ x.freight)
  return {q with
    passengerFare := q.passengerFare+x.passenger, fareDomesticPortion := q.fareDomesticPortion+x.domesticPassengerPortion,
    fareOffshore := q.fareOffshore+x.offshorePassengerPortion, freightForHire := q.freightForHire+x.freight,
    freightOffshore := q.freightOffshore+x.offshoreFreightPortion}

structure CharterCosts where
  trip : AirPayment
  waiting : FlightExtra
  deadhead : FlightExtra
  deriving Repr, ToJson, FromJson

def charterTax (x : CharterCosts) : Option (Nat × Nat) := do
  guard ((priceAir x.trip).isSome && !x.trip.beginsAfterSunset)
  let waited ← addFlightCharge x.trip x.waiting
  let final ← addFlightCharge waited x.deadhead
  let bill ← priceAir final
  return (bill.transport.priceRelatedCents,bill.transport.freightCents)

def charterTerms (cargo : Bool) (x : CharterCosts) : Findings :=
  [showIf true (match charterTax x with
    | some (p,f) => if cargo then .units "freight tax including waiting and repositioning, cents" f
        else .units "passenger percentage tax including waiting and repositioning, cents" p
    | none => .missing "Reconcile the route and prices for waiting time and aircraft movement in deadhead service.")]

def returnedAircraft : CharterCosts := ⟨offshoreLeg,⟨10,0,0,4,0⟩,⟨20,0,10,8,4⟩⟩
def charterRule (cargo : Bool) := ReviewEvidence.rule (charterTerms cargo) returnedAircraft
theorem separately_allocable_charges :
    charterTax returnedAircraft = some (525,175) ∧
    charterTax {returnedAircraft with trip := awardLight} = some (0,0) ∧
    charterTax {returnedAircraft with waiting := ⟨10,0,0,4,5⟩} = none := by decide +kernel

structure RoutePoint where
  name : String
  latitudeMilliDegrees : Int
  westOf30West : Bool
  eastOfInternationalDateLine : Bool
  countryOfSouthAmerica : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def northernWestern (p : RoutePoint) :=
  p.latitudeMilliDegrees > 0 && p.westOf30West && p.eastOfInternationalDateLine && !p.countryOfSouthAmerica

-- One origin, potential turning/outside point and endpoint. Use the
-- actual route, including outside points where the aircraft does not land.
structure AirCrossing where
  fromPoint : RoutePoint
  viaPoint : RoutePoint
  toPoint : RoutePoint
  deriving Repr, ToJson, FromJson

def airBreaks (x : AirCrossing) : Option (Bool × Bool) := do
  guard ([x.fromPoint,x.viaPoint,x.toPoint].all (fun p => p.name != "" && p.latitudeMilliDegrees.natAbs ≤ 90000))
  guard (x.viaPoint.name != x.fromPoint.name && x.viaPoint.name != x.toPoint.name &&
    (x.fromPoint.name != x.toPoint.name || x.fromPoint == x.toPoint))
  let returning := x.fromPoint == x.toPoint
  let recrosses := northernWestern x.fromPoint && !northernWestern x.viaPoint && northernWestern x.toPoint
  return (returning,recrosses)

def airSplitEvidence (x : AirCrossing) : Findings :=
  match airBreaks x with
  | none => [showIf true (.missing "Distinct, consistent departure, turning or outside point, and end of this route.")]
  | some (returning,recrosses) =>
    [showIf true (.finding "Return transportation under §4263(e)" returning),
     showIf true (.finding "Leaves and reenters the northern portion under §4263(f)" recrosses),
     showIf (returning || recrosses) (.duty "Compute the transportation to the intervening point and the transportation after it separately."),
     showIf (returning || recrosses) (.reference x.viaPoint.name),
     showIf true (.units "transportations at this potential split" (if returning || recrosses then 2 else 1))]

def westernReturn : AirCrossing :=
  let a : RoutePoint := ⟨"New York",40641,true,true,false⟩
  ⟨a,⟨"Bogotá",4701,true,true,true⟩,a⟩
def splitRule := ReviewEvidence.rule airSplitEvidence westernReturn

theorem outside_or_return_leg :
    airBreaks westernReturn = some (true,true) ∧
    airBreaks {westernReturn with toPoint := ⟨"Miami",25793,true,true,false⟩} = some (false,true) ∧
    airBreaks {westernReturn with viaPoint := ⟨"Miami",25793,true,true,false⟩} = some (true,false) ∧
    northernWestern ⟨"Equator",0,true,true,false⟩ = false := by decide +kernel
end TaxLaw.ReviewProcedure

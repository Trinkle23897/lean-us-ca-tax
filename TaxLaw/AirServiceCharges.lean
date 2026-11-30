import TaxLaw.MarketEntries
import TaxLaw.PassageTax

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive TicketPort where
  | continental | alaskaHawaii | canadaMexico (continentalMiles : Nat) (excludedByTreaty : Bool)
  | foreignPort
  deriving Repr, BEq, ToJson, FromJson
def usAirPort (p : TicketPort) := p == .continental || p == .alaskaHawaii
def zonePort : TicketPort → Bool
  | .canadaMexico d excluded => d ≤ 225 && !excluded
  | _ => false

structure AirRoute where
  origin : TicketPort
  destination : TicketPort
  -- A through international ticket may have a distinct domestic portion.
  domesticPortion : Bool := false
  connectingMinutes : Nat := 0
  longestDomesticConnection : Nat := 0
  militaryLeaveFirstAvailableWithin12Hours : Bool := false
  -- §4262(b) applies only to a qualifying offshore portion.
  leavesAndReentersUSOrZone : Bool := false
  includesProhibitedZonePortLink : Bool := false
  maxDirectLineMilesOutside : Nat := 0
  zoneNoticeActive : Bool := false
  zoneNoticeEnded : Bool := false
  deriving Repr, ToJson, FromJson

def domesticUS (r : AirRoute) := usAirPort r.origin && usAirPort r.destination
def through225 (r : AirRoute) :=
  (usAirPort r.origin || zonePort r.origin) && (usAirPort r.destination || zonePort r.destination)
def seamless (r : AirRoute) :=
  !through225 r && (r.connectingMinutes ≤ 720 || r.militaryLeaveFirstAvailableWithin12Hours) &&
    r.longestDomesticConnection ≤ 720
def separatedOffshore (r : AirRoute) :=
  r.leavesAndReentersUSOrZone && !r.includesProhibitedZonePortLink && r.maxDirectLineMilesOutside > 225

structure DepartureProfile where
  departingSecondPrevYear : Nat
  largeAirportWithin75Miles : Bool
  grandfatheredSubsidy : Bool
  noPavedConnection : Bool
  deriving Repr, ToJson, FromJson

def ruralAirport4261 (p : DepartureProfile) :=
  p.departingSecondPrevYear < 100000 &&
    (!p.largeAirportWithin75Miles || p.grandfatheredSubsidy || p.noPavedConnection)
def ruralLeg (p : DepartureProfile × DepartureProfile) := ruralAirport4261 p.1 || ruralAirport4261 p.2

inductive FlightUse where
  | ordinary | mineralHelicopter | timberFlight | emergencyHelicopter | emergencyDedicatedPlane
  | skydiving | waterSeaplane | section4043
  deriving Repr, BEq, ToJson, FromJson
inductive ManagementPurchase where
  | administration | insurance | maintenance | pilot | safety | otherSupport
  deriving Repr, BEq, ToJson, FromJson

-- One-way itinerary or separately allocable homogeneous part. Record
-- domestic segments as purchased when a reroute changes no fare.
structure AirPayment where
  aircraft : SpecialExcise.Aircraft
  route : AirRoute
  use : FlightUse := .ordinary
  publicFacilityDisqualifies : Bool := false
  paidAbroad : Bool := false
  overseasOrder : Bool := false
  passengerFare : Nat := 0
  fareDomesticPortion : Nat := 0
  fareOffshore : Nat := 0
  domesticSegments : List (DepartureProfile × DepartureProfile) := []
  unchangedFareReroute : Bool := false
  passengers : Nat := 1
  milesAndDiscountRights : Nat := 0
  management : Option ManagementPurchase := none
  shortLeaseFromManagerDays : Option Nat := none
  passengerManagement : Nat := 0
  freightManagement : Nat := 0
  freightForHire : Nat := 0
  attributableJointShippingCost : Nat := 0
  freightOffshore : Nat := 0
  continuousCargoExport : Bool := false
  establishedLineExcessBaggage : Bool := false
  collectedPassengerCents : Nat := 0
  unusedTicketRefundCents : Nat := 0
  overseasFreightUnpaid : Bool := false
  laterDeparture : Bool := false
  beginsAfterSunset : Bool := false
  deriving Repr, ToJson, FromJson

def airActivityRelief (x : AirPayment) :=
  !x.publicFacilityDisqualifies && (x.use == .mineralHelicopter || x.use == .timberFlight)
def fullAirRelief (x : AirPayment) :=
  [FlightUse.emergencyHelicopter,.emergencyDedicatedPlane,.skydiving,.section4043].contains x.use ||
    (x.use == .waterSeaplane && !x.publicFacilityDisqualifies)
def protectedManagement (x : AirPayment) := x.management.isSome && x.shortLeaseFromManagerDays.all (fun n => n > 31)
def pctRoute (x : AirPayment) :=
  let r := x.route
  (!x.paidAbroad || domesticUS r) &&
    (through225 r || (r.domesticPortion && !seamless r))
def airFareSubject (x : AirPayment) :=
  let base := if through225 x.route then x.passengerFare else x.fareDomesticPortion
  if fullAirRelief x || airActivityRelief x || !pctRoute x then 0 else
    base-(if separatedOffshore x.route then x.fareOffshore else 0)-
      (if protectedManagement x then x.passengerManagement else 0)
def cargoTaxableFare (x : AirPayment) :=
  if fullAirRelief x || !domesticUS x.route || x.continuousCargoExport || x.establishedLineExcessBaggage then 0
  else x.freightForHire+x.attributableJointShippingCost-
    (if separatedOffshore x.route then x.freightOffshore else 0)-
    (if protectedManagement x then x.freightManagement else 0)

def routeRates (x : AirPayment) : SpecialExcise.Transit :=
  let r := x.route
  let airfare := airFareSubject x
  let legs := if airfare > 0 then x.domesticSegments else []
  let residual := x.passengerFare - (if protectedManagement x then x.passengerManagement else 0)
  let facility := !fullAirRelief x && residual > 0 && (usAirPort r.origin || usAirPort r.destination) &&
    !(pctRoute x && through225 r && !separatedOffshore r)
  let limited := through225 r && (r.origin == .alaskaHawaii || r.destination == .alaskaHawaii)
  let users := if facility then x.passengers else 0
  ⟨x.aircraft,airfare,cargoTaxableFare x,x.passengers*legs.length,
    x.passengers*(legs.filter ruralLeg).length,if limited then 0 else users,
    if limited && usAirPort r.origin then users else 0,true⟩

structure AirReceipt where
  transport : SpecialExcise.Ticket
  milesCents : Nat
  dueOnPaymentCents : Nat
  sunsetsOverpayment : Nat
  recoverFromTicketRefund : Nat
  remainingInitialCarrier : Nat
  deliveryRecipientCents : Nat
  deriving Repr, DecidableEq, ToJson

def airCharges (x : AirPayment) : AirReceipt :=
  let ticket := SpecialExcise.passage (routeRates x)
  let miles := (15*x.milesAndDiscountRights+1)/2
  let due := ticket.totalCents+miles
  let over := if x.beginsAfterSunset then ticket.totalCents else 0
  let owing := ticket.totalCents-over-ticket.freightCents-x.collectedPassengerCents
  let recoup := min owing x.unusedTicketRefundCents
  let delivery := x.paidAbroad && x.overseasFreightUnpaid && !x.beginsAfterSunset
  ⟨ticket,miles,due,over,recoup,owing-recoup,if delivery then ticket.freightCents else 0⟩

def priceAir (x : AirPayment) : Option AirReceipt := do
  guard (x.fareDomesticPortion ≤ x.passengerFare && x.fareOffshore ≤ x.passengerFare &&
    x.freightOffshore ≤ x.freightForHire+x.attributableJointShippingCost &&
    (x.passengerFare == 0 || x.passengers > 0) && (SpecialExcise.flightCharge (routeRates x)).isOk)
  return airCharges x

def journeyTaxRows (x : AirPayment) : TradeRows :=
  let a := airCharges x
  let s := a.transport
  let t := routeRates x
  let fare := ratioIf true s.priceRelatedCents 100
  let amount (p : Nat) := ratioIf true p 100
  let rural := x.domesticSegments.flatMap (fun z => [z.1,z.2]) |>.filter ruralAirport4261
  let airports (p : DepartureProfile → Bool) := countIf true (rural.filter p).length
  let manager (k : ManagementPurchase) := valueIf (protectedManagement x && x.management == some k)
    (x.passengerManagement+x.freightManagement : Nat)
  let air (k : FlightUse) := traceIf (x.use == k && (airActivityRelief x || fullAirRelief x)) "Purpose relief"

  List.flatten
    [[[fare],
      [amount s.segmentsCents],
      [countIf true t.passengerDomesticSegments]],
     List.replicate 4 [countIf x.unchangedFareReroute t.passengerDomesticSegments],
     [[amount s.facilitiesCents],
      [valueIf (pctRoute x && through225 x.route && !separatedOffshore x.route) 0],
      [amount (1140*t.reducedAlaskaHawaiiDepartures)],
      [amount (s.totalCents-s.freightCents)],
      [countIf true t.ruralOfThose]],
     List.replicate 3 [countIf true rural.length],
     [[airports (fun p => !p.largeAirportWithin75Miles)],
      [airports DepartureProfile.grandfatheredSubsidy],
      [airports DepartureProfile.noPavedConnection],
      [valueIf (x.paidAbroad && !domesticUS x.route) 0],
      [amount a.milesCents],
      [amount a.milesCents],
      [checkIf (x.milesAndDiscountRights > 0) "Related-party reallocation"]],
     List.replicate 5 [amount 520, amount 2290, amount 1140],
     [[amount 520],
      [amount 2290, amount 1140],
      [checkIf true "Calendar-year indexed amounts"],
      [ratioIf x.laterDeparture 520 100]],
     List.replicate 4 [valueIf (protectedManagement x) (x.passengerManagement+x.freightManagement : Nat)],
     [[manager .administration],
      [manager .insurance],
      [manager .maintenance],
      [manager .pilot],
      [manager .safety],
      [manager .otherSupport],
      [traceIf (protectedManagement x) "Owner or eligible lessee"],
      [traceIf (x.shortLeaseFromManagerDays.any (fun d => d ≤ 31)) "Disqualified management lease"],
      [valueIf (protectedManagement x) (x.passengerManagement+x.freightManagement : Nat)],
      [valueIf (airActivityRelief x) 0],
      [air .mineralHelicopter],
      [air .timberFlight],
      [valueIf (airActivityRelief x) 0],
      [traceIf (x.use == .emergencyHelicopter || x.use == .emergencyDedicatedPlane) "Emergency care"],
      [air .emergencyHelicopter],
      [air .emergencyDedicatedPlane],
      [air .skydiving],
      [air .waterSeaplane],
      [air .section4043]],
     List.replicate 4 [dateIf true ⟨2028,9,30⟩],
     [[ratioIf x.beginsAfterSunset (s.totalCents-s.freightCents : Nat) 100],
      [ratioIf x.beginsAfterSunset (a.sunsetsOverpayment-s.freightCents : Nat) 100]]]

end TaxLaw.BusinessCreditsLaw

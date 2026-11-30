import TaxLaw.MarketEntries
import TaxLaw.AirServiceCharges

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def taxablePassageRows (x : AirPayment) : TradeRows :=
  let r := x.route
  let amount (b : Bool) := valueIf b (airFareSubject x)
  let excluded := valueIf (separatedOffshore r) x.fareOffshore
  let special := seamless r && r.domesticPortion
  let zone := zonePort r.origin || zonePort r.destination

  List.flatten
    [[[amount true],
      [amount (through225 r)],
      [amount (!through225 r && r.domesticPortion && !seamless r)]],
     List.replicate 3 [excluded],
     [[traceIf r.includesProhibitedZonePortLink "Zone link blocks offshore exclusion"],
      [traceIf r.includesProhibitedZonePortLink "Zone link blocks offshore exclusion"]],
     List.replicate 3 [excluded],
     [[countIf (separatedOffshore r) r.maxDirectLineMilesOutside],
      [traceIf (r.origin == .continental || r.destination == .continental) "Continental endpoint"],
      [traceIf (r.origin == .continental || r.destination == .continental) "Continental endpoint"],
      [countIf zone 225],
      [valueIf special 0],
      [countIf special r.connectingMinutes],
      [countIf special r.longestDomesticConnection],
      [traceIf (special && r.militaryLeaveFirstAvailableWithin12Hours) "Deemed connection within twelve hours"],
      [checkIf (pctRoute x) "Include waiting and deadhead"]],
     List.replicate 3 [traceIf r.zoneNoticeActive "Country exclusion applies as noticed"],
     List.replicate 3 [traceIf r.zoneNoticeEnded "Restore designated zone"],
     List.replicate 3 [checkIf r.zoneNoticeActive "Confirm area and appropriate tax under qualified agreement"],
     [[countIf r.zoneNoticeActive 90]]]


def carrierCollectionsRows (x : AirPayment) : TradeRows :=
  let a := airCharges x
  let noCargo := a.transport.totalCents-a.transport.freightCents

  [[ratioIf (x.paidAbroad && x.overseasOrder) noCargo 100],
   [ratioIf (x.unusedTicketRefundCents > 0) a.recoverFromTicketRefund 100],
   [ratioIf true a.remainingInitialCarrier 100],
   [checkIf (!x.paidAbroad && noCargo == 0) "Establish exclusion at payment"],
   [checkIf true "Treat return as separate transportation"],
   [checkIf true "Split itinerary leaving and reentering northern Western Hemisphere"]]

def cargoPaymentRows (x : AirPayment) : TradeRows :=
  let a := airCharges x
  let n := a.transport.freightCents

  List.flatten
    [[[ratioIf true n 100],
      [ratioIf (a.deliveryRecipientCents == 0) n 100]],
     List.replicate 3 [ratioIf (a.deliveryRecipientCents > 0) a.deliveryRecipientCents 100],
     [[valueIf (x.attributableJointShippingCost > 0) (cargoTaxableFare x)]],
     List.replicate 4 [dateIf true ⟨2028,9,30⟩],
     [[ratioIf x.beginsAfterSunset n 100],
      [ratioIf x.beginsAfterSunset n 100]]]

def cargoScopeRows (x : AirPayment) : TradeRows :=
  let r := x.route

  [[valueIf (domesticUS r) (cargoTaxableFare x)],
   [valueIf true (x.freightForHire+x.attributableJointShippingCost-cargoTaxableFare x : Nat)],
   [valueIf (separatedOffshore r) x.freightOffshore],
   [valueIf x.continuousCargoExport 0],
   [valueIf x.establishedLineExcessBaggage 0],
   [checkIf (domesticUS r) "Include waiting and deadhead"]]

def aircraftWeightRows (x : AirPayment) : TradeRows :=
  let p := x.aircraft

  [[valueIf (SpecialExcise.light p) 0],
   [countIf true p.certificatedPounds],
   [traceIf p.solelySightseeing "Not established line"],
   [traceIf p.jetNotRotorOrPropeller "Jet defeats weight exception"]]

def groupAircraftRows (x : AirPayment) : TradeRows :=
  let p := x.aircraft

  List.flatten
    [List.replicate 4 [valueIf (SpecialExcise.affiliate p) 0],
     [[traceIf p.availableToOutsideHire "Outside hire defeats group exclusion on this flight"],
      [checkIf p.groupOwnsOrLeasesInterMemberPayment "1504(a) with all corporations includible"]]]


def majorDestination : DepartureProfile := ⟨100000,false,false,false⟩
def offshoreLeg : AirPayment :=
  {aircraft := ⟨8500,true,false,true,false,true⟩,
   route := {origin := .continental, destination := .alaskaHawaii, leavesAndReentersUSOrZone := true, maxDirectLineMilesOutside := 790},
   passengerFare := 450, fareOffshore := 400, domesticSegments := [(majorDestination,majorDestination)],
   freightForHire := 100,freightOffshore := 80}
def awardLight : AirPayment :=
  {offshoreLeg with aircraft := ⟨6000,false,false,false,false,false⟩, milesAndDiscountRights := 200}

theorem hawaii_adds_to_partial_domestic_ticket :
    (airCharges offshoreLeg).transport = ⟨false,false,375,520,1140,125,2160⟩ ∧
    (airCharges awardLight).dueOnPaymentCents = 1500 := by decide +kernel
theorem stopover_beyond_twelve_hours :
    seamless {origin := .foreignPort,destination := .continental,connectingMinutes := 720} = true ∧
    seamless {origin := .foreignPort,destination := .continental,connectingMinutes := 721} = false ∧
    zonePort (.canadaMexico 225 false) = true ∧ zonePort (.canadaMexico 226 false) = false := by decide +kernel

def airExcisesCalcRule (k : String) (x : AirPayment) : Option (Resolution AirReceipt) := do
  guard (["US:4261","US:4262","US:4263","US:4271","US:4272","US:4281","US:4282"].contains k)
  let r ← priceAir x
  return .onlyWhen true r r

theorem airExcisesCalc_exact (k : String) (x : AirPayment) (r : AirReceipt) :
    resolve (airExcisesCalcRule k) x = some r ↔ permits (airExcisesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AirItineraryIssue where
  | journeyTax (facts : AirPayment)
  | taxablePassage (facts : AirPayment)
  | carrierCollections (facts : AirPayment)
  | cargoPayment (facts : AirPayment)
  | cargoScope (facts : AirPayment)
  | aircraftWeight (facts : AirPayment)
  | groupAircraft (facts : AirPayment)
  deriving Repr, ToJson, FromJson

def airExcisesPlan : AirItineraryIssue → Plan TradeEffect
  | .journeyTax x => ⟨"US:4261",journeyTaxRows x⟩
  | .taxablePassage x => ⟨"US:4262",taxablePassageRows x⟩
  | .carrierCollections x => ⟨"US:4263",carrierCollectionsRows x⟩
  | .cargoPayment x => ⟨"US:4271",cargoPaymentRows x⟩
  | .cargoScope x => ⟨"US:4272",cargoScopeRows x⟩
  | .aircraftWeight x => ⟨"US:4281",aircraftWeightRows x⟩
  | .groupAircraft x => ⟨"US:4282",groupAircraftRows x⟩

abbrev airExcisesRule := readPlan airExcisesPlan
theorem airExcises_cases (k : String) (x : AirItineraryIssue) (v : Judgments TradeEffect) :
    resolve (airExcisesRule k) x = some v ↔ permits (airExcisesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw

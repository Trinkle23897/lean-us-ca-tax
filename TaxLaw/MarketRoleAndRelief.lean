import TaxLaw.StreamlinedRetailAgreement

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw RetailTransactionsLaw
open California (Date)

/-- The vehicle rental exception applies only from 2023. -/
def onMarketDay (d : Date) (x : Listing) : Listing :=
  let p := x.platform
  {x with platform := {p with
    tangibleForDeliveryInCA := d.valid && d.stamp ≥ 20191001 && p.tangibleForDeliveryInCA,
    rental := if d.year < 2023 then none else p.rental}}
def platformRoleRows (src : String) (p : Date × Listing) : Plan RegionalEffect :=
  let x := onMarketDay p.1 p.2
  let m := x.platform.facts
  let row := regionalRow
  let channel := fun (f : Retail.Channel → Bool) => row (m.channels.any f) "Connecting activity."
  let task := fun (f : Retail.Task → Bool) => row (m.tasks.any f) "Seller product activity."
  ⟨src,[row (p.1.valid && p.1.year ≥ 2022) "Chapter definitions." ++
      seek (!p.1.valid || p.1.year < 2022) "Verify date and earlier fee treatment.",
    row x.platform.tangibleForDeliveryInCA "Marketplace including remote offer without physical presence.",
    row (marketContract x.platform) "Both activity tests met under contract for consideration." ++
      row (coveredPlatform x.platform) "Facilitator after referral, delivery and vehicle rental exceptions.",
    row (!m.channels.isEmpty) "At least one qualifying channel, directly or through related persons.",
    channel (· matches .communication),channel (· matches .infrastructure),
    channel (· matches .virtualCurrency),channel (· matches .development),
    row (!m.tasks.isEmpty) "At least one qualifying seller activity, directly or through related persons.",
    task (· matches .payment),task (· matches .fulfillment),task (· matches .listing),task (· matches .pricing),
    task (· matches .branding),task (· matches .order),task (· matches .service),
    row (facilitatedRetail x) "Marketplace seller regardless of independent collection or permit status."]⟩
def part30Rows (src : String) (p : FeeScope) : Plan RegionalEffect :=
  let day := p.eventDay.valid && p.eventDay.stamp ≥ 20250627
  let row := fun b => regionalRow (day && b)
  ⟨src,[row true "Scope of marketplace chapter." ++ seek (!day) "Verify operative fee definitions.",
    row p.relatedUnder267bAndRegulations "Related under IRC §267(b) and regulations.",
    row (Shops.withinFee p.fee) "Part 30 fee including battery, lumber, electronic waste and tire charges.",
    row (p.fee == .part21_1) "Part 21.1 fee excluded."]⟩
def platformDeliveryRows (src : String) (p : Date × Listing) : Plan RegionalEffect :=
  let x := onMarketDay p.1 p.2
  let d := x.platform.facts.delivery.getD ⟨false,false,false,0,false⟩
  let service := d.onlineLocalPickup && d.localUnrelatedMerchant && d.neitherFreightMailNorPosted && d.distanceFeet ≤ 396000
  let mayElect := service && marketContract x.platform
  let row := regionalRow
  ⟨src,[row (x.platform.tangibleForDeliveryInCA && Retail.excludedNetwork d) "Delivery network exempt from facilitator role.",
    row true "Definitions.",row service "Website or mobile delivery network company.",
    row service "Local pickup and customer delivery at most 75 miles.",
    row d.localUnrelatedMerchant "Local third party outside common ownership and control.",
    row d.neitherFreightMailNorPosted "Local product.",
    row mayElect "May elect. Department prescribes reasonable manner, duration and retention rules." ++
      row (mayElect && d.election && coveredPlatform x.platform) "Facilitator by election."]⟩
structure PassengerBroker where
  day : Date
  accessoryIncluded : Bool
  vehicleCode465 : Bool
  leaseContinuingSaleAndPurchase : Bool
  leasesToPublic : Bool
  registeredSalesOrUse : Bool
  paidThroughSelfOrRelatedOnlineMarket : Bool
  related267 : Bool
  deriving Repr, ToJson, FromJson
def passengerBroker (p : PassengerBroker) : Shops.CarBroker :=
  ⟨p.paidThroughSelfOrRelatedOnlineMarket,p.vehicleCode465 && p.leaseContinuingSaleAndPurchase,
    p.leasesToPublic && p.registeredSalesOrUse,p.related267⟩
def passengerBrokerRows (src : String) (p : PassengerBroker) : Plan RegionalEffect :=
  let x := passengerBroker p
  let rental := x.passengerVehicleLeaseContinuingSalePurchase
  let day := p.day.valid && p.day.year ≥ 2023
  let row := regionalRow
  ⟨src,[row (day && Shops.isRentalException x) "No facilitator role for this rental." ++ seek (!day) "Check operative date.",
    row day "Vehicle rental definitions.",row (rental && p.accessoryIncluded) "Includes optional accessory.",
    row p.vehicleCode465 "Passenger vehicle.",row rental "Passenger vehicle rental.",
    row x.registeredPublicRentalBusiness "Rental company.",
    row (rental && x.throughControlledOnlineForConsideration) "Online vehicle rental broker."]⟩
def marketActRows (src : String) (p : Operation) : Plan RegionalEffect :=
  ⟨src,[startsOn true ⟨2019,10,1⟩,regionalRow (severable p == some true) "Independently operative application." ++
    seek (!p.day.valid) "Verify transaction date."]⟩

structure PlatformTotals where
  day : Date
  sale : Listing
  sellerDeliveries : Retail.Years
  /-- One California delivery through this market, on its own or another's account. -/
  thisCADeliveryCents : Nat
  deriving Repr, ToJson, FromJson

def participantVolume (p : PlatformTotals) (platform : Bool) : Retail.Years :=
  if platform then p.sale.platform.facts.nexus.stateDeliveries else p.sellerDeliveries
def exchangeVolumeRows (src : String) (p : PlatformTotals) : Plan RegionalEffect :=
  let x := onMarketDay p.day p.sale
  let row := fun (platform : Bool) (label : String) =>
    let b := if platform then coveredPlatform x.platform else facilitatedRetail x
    let y := participantVolume p platform
    let sale := p.thisCADeliveryCents
    let amount := regionalAmount b
    regionalRow b label ++ amount y.prior.sum ++ amount y.beforeThisSale.sum ++
      amount (y.beforeThisSale.sum + sale) ++
      regionalRow (b && Retail.reaches y) "Economic nexus threshold previously exceeded." ++
      regionalRow (b && !Retail.reaches y && Retail.reaches y sale) "Threshold first exceeded by this delivery."
  ⟨src,[regionalRow true "Combined California delivery sales under §6203. Prior year, current before, current after.",
    row true "Own, related and facilitated sales.",row false "All own and facilitated sales. Add related sales under §6203."]⟩

structure HistoricPlatformClaim where
  listing : Listing
  day : Date
  fee : Option Shops.Charge
  agencyAcceptsFacts : Bool
  goodFaith : Bool
  sourcingErrorUnderDistrictOrFeeLaw : Bool
  periodTaxAndFeeOnUnrelatedSales : Nat
  reliefAlreadyGranted : Nat
  uncollected : Nat
  collectedNotRemitted : Nat
  deriving Repr, ToJson, FromJson
def marketClaim (p : HistoricPlatformClaim) : ErrorClaim :=
  let x := onMarketDay p.day p.listing
  ⟨⟨p.day,facilitatedRetail x && x.platform.facts.saleOfUnrelatedSeller && p.fee.all Shops.withinFee,
     p.agencyAcceptsFacts && p.goodFaith && !p.sourcingErrorUnderDistrictOrFeeLaw,
     p.periodTaxAndFeeOnUnrelatedSales,p.reliefAlreadyGranted,p.uncollected,p.collectedNotRemitted⟩,
     p.fee.isSome,owes p.fee.isSome x == .sellerAfter6046⟩
def platformReliefRows (src : String) (p : HistoricPlatformClaim) : Plan RegionalEffect :=
  let x := onMarketDay p.day p.listing
  let c := marketClaim p
  let a := RetailTransactionsLaw.relief c
  let limits := a.getD ⟨0,0,0,false⟩
  let b := a.isSome && p.day.year < 2023
  let rate := Shops.percent p.day
  let tier := fun (n : Nat) => [clause (b && rate == n) False (RegionalEffect.percent n 1)]
  let row := regionalRow
  ⟨src,[regionalAmount a.isSome limits.platformReliefCents ++ seek a.isNone "Check operative period and fee.",
    row (b && facilitatedRetail x) "Eligible sale through marketplace before 2023.",
    row x.throughOperatedMarketOnBehalfOfAnother "Sale for another person.",
    row x.platform.facts.saleOfUnrelatedSeller "Unrelated seller.",
    row c.claim.satisfactoryGoodFaithNotSourcing "Good faith demonstrated. No disqualifying sourcing error.",
    regionalAmount a.isSome limits.sellerReliefCents ++ row c.liabilityShiftedToSellerUnder6046 "§6046 seller bears tax." ++
      row a.isSome "Department may prescribe claim method.",
    regionalAmount b (rate*p.periodTaxAndFeeOnUnrelatedSales/100 - p.reliefAlreadyGranted),
    tier 7,tier 5,tier 3,
    row true "Collected amounts still owed." ++ regionalAmount true p.collectedNotRemitted]⟩
def buyerPlatformTotals : PlatformTotals :=
  ⟨⟨2025,8,1⟩,listing true false,(splitSales 0).1,1⟩
def deliveryListing (feet : Nat) (elect : Bool) : Listing :=
  let x := listing true false
  {x with platform := {x.platform with facts := {x.platform.facts with delivery := some (radius feet elect)}}}
def platformClaimExample : HistoricPlatformClaim :=
  ⟨listing true true,⟨2022,12,31⟩,some .tire,true,true,false,200000,500,10000,1800⟩
theorem radius_and_reassigned_liability :
    facilitatedRetail (deliveryListing 396000 false) = false ∧
    facilitatedRetail (deliveryListing 396000 true) = true ∧
    facilitatedRetail (deliveryListing 396001 false) = true ∧
    RetailTransactionsLaw.relief (marketClaim platformClaimExample) = some ⟨5500,0,1800,true⟩ ∧
    RetailTransactionsLaw.relief (marketClaim {platformClaimExample with listing := listing true false}) =
      some ⟨5500,5500,1800,true⟩ := by decide +kernel

end TaxLaw.StateProcedureLaw

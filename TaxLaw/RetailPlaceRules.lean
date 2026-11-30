import TaxLaw.DirectUseTaxPermits
import TaxLaw.DistrictOrders
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- One item or allocated slice. Charges are separate. Billed price
-- includes the listed taxes and excludes the delivery charge.
structure RetailPrice where
  billedCents : Nat
  deliveryCents : Nat
  deliverySubjectToStateTax : Bool
  stateTaxIncludedCents : Nat
  bradleyBurnsIncludedCents : Nat
  districtTaxIncludedCents : Nat
  deriving Repr, ToJson, FromJson
def excludedSalesTaxes (q : RetailPrice) :=
  q.stateTaxIncludedCents + q.bradleyBurnsIncludedCents + q.districtTaxIncludedCents
def taxableFreight (q : RetailPrice) := if q.deliverySubjectToStateTax then q.deliveryCents else 0
def localBillCents (q : RetailPrice) :=
  q.billedCents - excludedSalesTaxes q + taxableFreight q
theorem constituent_local_amounts (q : RetailPrice) (h : excludedSalesTaxes q ≤ q.billedCents) :
    localBillCents q + excludedSalesTaxes q = q.billedCents + taxableFreight q := by
  unfold localBillCents
  omega
inductive Dispatch where
  | byRetailer | byAgent | sellerToCommonCarrier | agentToCommonCarrier
  | sellerToOtherCarrier | customerPickup
  deriving DecidableEq, Repr, ToJson, FromJson
def interstateDispatch (d : Dispatch) :=
  [Dispatch.byRetailer,.byAgent,.sellerToCommonCarrier,.agentToCommonCarrier].contains d
structure RetailSiteOrder where
  sale : SaleLocationFacts
  digital : Option DigitalAccount
  salesTaxAtIssue : Bool
  price : RetailPrice
  permanentCaliforniaPlace : Bool
  californiaRetailPlaces : List Nat
  placeUnderBoardRegulations : Option BusinessPlace
  dispatch : Dispatch
  deliveredHere : Option Nat
  contractRequiresShipment : Bool
  jetFuel : Bool
  pointOfDeliveryToAircraft : Option Nat
  deriving Repr, ToJson, FromJson
def retailSourceAvailable (r : RetailSiteOrder) :=
  r.sale.date.valid && r.sale.date.year ≥ 2025 && r.sale.retail && r.sale.sellerIsRetailer &&
    (physicalSubject r.sale.subject || (retailDigitalLocation r.sale).isSome)
def districtDigitalParty (r : RetailSiteOrder) : SalesAct.Party :=
  if !GoodsLaw.inEdition true r.sale.date || !electronicSubject r.sale.subject
  then .inactive
  else match r.digital with
    | none => .requireReview
    | some d => digitalParty r.salesTaxAtIssue ⟨r.sale,d⟩
def waiverPlace (r : RetailSiteOrder) : LocationEffect :=
  match (r.digital.map (·.expectedFirstUses)).getD [] with
  | [p] => locationEffect (firstUseKey p)
  | _ => .review "Verify the applicable first-use business location and allocate a multisite transaction."
def outletFacts (burns : Bool) (r : RetailSiteOrder) : Local.Delivery :=
  ⟨r.deliveredHere.isNone && interstateDispatch r.dispatch,
    r.permanentCaliforniaPlace && r.californiaRetailPlaces.length == 1,
    burns && r.jetFuel,taxableFreight r.price,r.price.billedCents - excludedSalesTaxes r.price⟩
def physicalRetailPlace (burns : Bool) (r : RetailSiteOrder) : LocationEffect :=
  match Local.atStore (outletFacts burns r) with
  | .outside => .outsideCalifornia
  | .singlePlace => locationEffect r.californiaRetailPlaces.head?
  | .deliveryToAircraft => locationEffect r.pointOfDeliveryToAircraft
  | .byRegulation =>
    match r.placeUnderBoardRegulations with
    | none => .review "Identify the place of sale under board regulations and allocate if necessary."
    | some site => locationEffect (firstUseKey site)
def regionalRetailPlace (burns : Bool) (r : RetailSiteOrder) : LocationEffect :=
  match retailDigitalLocation r.sale with
  | none => physicalRetailPlace burns r
  | some site =>
    match districtDigitalParty r with
    | .requireReview => .review "Check the pair's digital sales and any waiver of direct payment."
    | .retailerAfterWaiver => if r.salesTaxAtIssue then waiverPlace r else site
    | _ => site

inductive DistrictTaxEffect where
  | site (place : LocationEffect)
  | cents (amount : Nat)
  | millionthsOfCent (numerator : Nat)
  | ratePPM (rate : Nat)
  | instruction (text : String)
  | review (question : String)
  deriving Repr, DecidableEq, ToJson
def districtMoney (millionths : Nat) : DistrictTaxEffect :=
  if millionths % 1000000 == 0 then .cents (millionths/1000000)
  else .millionthsOfCent millionths
def districtClause (b : Bool) (message : String) : List (Norm DistrictTaxEffect) :=
  [clause b False (.instruction message)]
def regionalPlaceRows (key : String) (burns : Bool) (r : RetailSiteOrder) : Plan DistrictTaxEffect :=
  let active := retailSourceAvailable r
  let digital := (retailDigitalLocation r.sale).isSome
  let method := Local.atStore (outletFacts burns r)
  let result := DistrictTaxEffect.site (regionalRetailPlace burns r)
  let good := decide (excludedSalesTaxes r.price ≤ r.price.billedCents)
  let ordinary := [
    clause (active && (method == .outside || method == .singlePlace)) digital result,
    clause (active && digital) False result,
    clause (active && good) False (.cents (localBillCents r.price)),
    clause (active && !good) False (.review "Reconcile embedded state and local taxes with billed price.")]
  let regulated := [clause (active && !digital && method == .byRegulation) False result]
  if burns then ⟨key,[ordinary,regulated,
    [clause (active && !digital && method == .deliveryToAircraft) False result]]⟩
  else ⟨key,[ordinary ++ regulated]⟩

def localPickup : RetailSiteOrder :=
  let sale := {mediaDeliveryExample with
    subject := .tangibleSaleOrPurchase
    useEvent := some ⟨⟨2026,12,31⟩,false,none,some 2⟩}
  ⟨sale,none,true,⟨107750,500,false,6000,1250,500⟩,true,[1],none,
    .customerPickup,some 1,false,false,none⟩
def airportFuelExample : RetailSiteOrder :=
  {localPickup with
    jetFuel := true
    pointOfDeliveryToAircraft := some 2
    dispatch := .byRetailer
    deliveredHere := some 2
    price := {localPickup.price with deliverySubjectToStateTax := true}}
def localWaiverExample : RetailSiteOrder :=
  {localPickup with
    sale := waiverExample.sale
    digital := some waiverExample.account
    price := ⟨101,0,false,0,0,0⟩}
theorem jet_fuel_and_first_use_locations :
    regionalRetailPlace true airportFuelExample = .inCalifornia 2 ∧
    regionalRetailPlace false airportFuelExample = .inCalifornia 1 ∧
    localBillCents airportFuelExample.price = 100500 ∧
    regionalRetailPlace true {airportFuelExample with deliveredHere := none} = .outsideCalifornia ∧
    retailDigitalLocation localWaiverExample.sale = some (.inCalifornia 30) ∧
    regionalRetailPlace false localWaiverExample = .inCalifornia 23 := by decide +kernel
end TaxLaw.StateProcedureLaw

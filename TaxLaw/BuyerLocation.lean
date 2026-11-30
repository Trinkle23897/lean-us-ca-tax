import TaxLaw.DigitalSitus
import TaxLaw.DistrictOrdinance
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- A location key identifies a California site. None certifies a location
-- outside California. An empty list certifies that no address was provided.
inductive AddressUse where
  | billing | shippingOrDelivery | paymentInstrumentMail | mailing | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure BuyerAddress where
  kind : AddressUse
  here : Option Nat
  sequence : Nat
  deriving Repr, ToJson, FromJson
inductive LocationEffect where
  | inCalifornia (site : Nat) | outsideCalifornia
  | instruction (rule : String) | review (question : String)
  deriving DecidableEq, Repr, ToJson
def locationEffect : Option Nat → LocationEffect
  | some n => .inCalifornia n
  | none => .outsideCalifornia

-- Recency breaks ties only among earlier California addresses in the
-- same statutory category. Contemporaneous addresses have equal priority.
def addressTier (earlier : Bool) (items : List BuyerAddress) (k : AddressUse) : List Nat :=
  let localItems := items.filter fun a => a.kind == k && a.here.isSome
  let newest := localItems.foldl (fun latest a => max latest a.sequence) 0
  localItems.filterMap (fun a => if !earlier || a.sequence == newest then a.here else none)
def buyerRecords (get : AddressUse → List Nat) : Shops.Addresses :=
  ⟨(get .billing).head?,(get .shippingOrDelivery).head?,
   (get .paymentInstrumentMail).head?,(get .mailing).head?⟩
def firstLocalTier (get : AddressUse → List Nat) : AddressUse :=
  if !(get .billing).isEmpty then .billing
  else if !(get .shippingOrDelivery).isEmpty then .shippingOrDelivery
  else if !(get .paymentInstrumentMail).isEmpty then .paymentInstrumentMail
  else .mailing
theorem first_local_tier_agrees (get : AddressUse → List Nat) :
    (get (firstLocalTier get)).head? = Shops.address (buyerRecords get) := by
  unfold firstLocalTier buyerRecords Shops.address
  cases h : get .billing <;> cases i : get .shippingOrDelivery <;>
    cases j : get .paymentInstrumentMail <;> simp [h,i,j]
def rankedLocation (get : AddressUse → List Nat) : LocationEffect :=
  match Shops.address (buyerRecords get) with
  | none =>
    if (get .other).isEmpty then .outsideCalifornia
    else .review "Determine the statutory category of the unranked California address."
  | some n =>
    if (get (firstLocalTier get)).all (· == n) then .inCalifornia n
    else .review "Reconcile conflicting California sites at the winning address tier."
def buyerLocation (current earlier : List BuyerAddress) : LocationEffect :=
  match current with
  | [] => rankedLocation (addressTier true earlier)
  | [a] => locationEffect a.here
  | _ => rankedLocation (addressTier false current)
theorem current_addresses_displace_history (a : BuyerAddress) (rest old other : List BuyerAddress) :
    buyerLocation (a :: rest) old = buyerLocation (a :: rest) other := by
  cases rest <;> rfl

-- The ordinary form concerns a sale or purchase of independently
-- established tangible personal property. For programs, distinguish
-- actual transfer of the medium from transfer of a right to use.
inductive LocationSubject where
  | tangibleSaleOrPurchase
  | program (item : Shops.Product) (transferredMedia transferredUseRight : Bool)
  deriving Repr, ToJson, FromJson
def soldOnMedia : LocationSubject → Bool
  | .program p media _ =>
    media && p.qualifyingTransferOrRightForConsideration && p.access.carriedOnPhysicalStorage
  | _ => false
def digitalSubject : LocationSubject → Bool
  | .program p .. => Shops.digital p
  | _ => false
def physicalSubject : LocationSubject → Bool
  | .tangibleSaleOrPurchase => true
  | other => soldOnMedia other
def electronicSubject : LocationSubject → Bool
  | .program p _ right =>
    right && p.qualifyingTransferOrRightForConsideration && Shops.digital p &&
      !p.access.carriedOnPhysicalStorage && (GoodsLaw.electronic p || GoodsLaw.accessed p)
  | _ => false

structure ExerciseSite where
  date : Date
  remoteAccess : Bool
  siteOfPersonAccessing : Option Nat
  siteWhereRightExercised : Option Nat
  deriving Repr, ToJson, FromJson
structure SaleLocationFacts where
  date : Date
  subject : LocationSubject
  retail : Bool
  sellerIsRetailer : Bool
  physicalAtSale : Option Nat
  inPerson : Bool
  sellerBusinessRequiredPermit6066 : Bool
  sellerPremisesHere : Option Nat
  sellerRecordsKeptInGoodFaithOrdinaryCourse : Bool
  uponSale : List BuyerAddress
  beforeSale : List BuyerAddress
  useEvent : Option ExerciseSite
  reasonableEffortForCompleteAccurateAddressShownToDepartment : Bool
  deriving Repr, ToJson, FromJson
def permittedPremises (x : SaleLocationFacts) :=
  x.inPerson && x.sellerBusinessRequiredPermit6066 && x.sellerPremisesHere.isSome
def useBuyerRecords (x : SaleLocationFacts) :=
  !x.inPerson && x.sellerRecordsKeptInGoodFaithOrdinaryCourse
def electronicLocation (x : SaleLocationFacts) : LocationEffect :=
  if permittedPremises x then locationEffect x.sellerPremisesHere
  else if useBuyerRecords x then buyerLocation x.uponSale x.beforeSale
  else .outsideCalifornia
def stateSaleLocation (x : SaleLocationFacts) : Option LocationEffect :=
  if !x.date.valid || x.date.year < 2025 then none
  else if physicalSubject x.subject then some (locationEffect x.physicalAtSale)
  else if x.date.year ≥ 2027 && electronicSubject x.subject then some (electronicLocation x)
  else none
def retailDigitalLocation (x : SaleLocationFacts) : Option LocationEffect :=
  if GoodsLaw.inEdition true x.date && x.retail && electronicSubject x.subject
  then some (electronicLocation x) else none
def rightLocation (e : ExerciseSite) :=
  if e.remoteAccess then e.siteOfPersonAccessing else e.siteWhereRightExercised
def presumedForCalifornia (x : SaleLocationFacts) :=
  GoodsLaw.inEdition true x.date && digitalSubject x.subject &&
    stateSaleLocation x == some .outsideCalifornia &&
    x.useEvent.any fun e => e.date.valid && (rightLocation e).isSome &&
       civilDay x.date ≤ civilDay e.date && civilDay e.date ≤ civilDay x.date + 90
def relievedDigitalRetailer (x : SaleLocationFacts) :=
  GoodsLaw.inEdition true x.date && x.sellerIsRetailer && electronicSubject x.subject &&
    electronicLocation x == .outsideCalifornia &&
    x.reasonableEffortForCompleteAccurateAddressShownToDepartment

def digitalDeliveryExample : SaleLocationFacts :=
  ⟨⟨2027,1,1⟩,.program (Shops.software false).product false true,true,true,some 1,false,
    false,none,true,[⟨.billing,none,3⟩],[⟨.billing,some 17,1⟩],
    some ⟨⟨2027,4,1⟩,true,some 23,none⟩,true⟩
def mediaDeliveryExample : SaleLocationFacts :=
  {digitalDeliveryExample with
    date := ⟨2026,12,31⟩
    subject := .program (Shops.software true).product true false}
def rankedDeliveryExample : SaleLocationFacts :=
  {digitalDeliveryExample with
    uponSale := []
    beforeSale := [⟨.mailing,some 10,1⟩,⟨.billing,some 30,3⟩,⟨.billing,none,4⟩,
      ⟨.shippingOrDelivery,some 45,5⟩,⟨.billing,some 12,2⟩]}
theorem buyer_priority_and_transition :
    stateSaleLocation mediaDeliveryExample = some (.inCalifornia 1) ∧
    stateSaleLocation {digitalDeliveryExample with date := ⟨2026,12,31⟩} = none ∧
    stateSaleLocation digitalDeliveryExample = some .outsideCalifornia ∧
    stateSaleLocation rankedDeliveryExample = some (.inCalifornia 30) ∧
    retailDigitalLocation rankedDeliveryExample = some (.inCalifornia 30) ∧
    retailDigitalLocation {rankedDeliveryExample with inPerson := true} = some .outsideCalifornia ∧
    relievedDigitalRetailer digitalDeliveryExample ∧ ¬relievedDigitalRetailer rankedDeliveryExample :=
  by decide +kernel
theorem place_of_remote_use_at_day_ninety :
    presumedForCalifornia digitalDeliveryExample ∧
    ¬presumedForCalifornia {digitalDeliveryExample with
      useEvent := some ⟨⟨2027,4,2⟩,true,some 23,none⟩} ∧
    ¬presumedForCalifornia {digitalDeliveryExample with
      useEvent := some ⟨⟨2027,1,2⟩,true,none,some 23⟩} := by decide +kernel
end TaxLaw.StateProcedureLaw

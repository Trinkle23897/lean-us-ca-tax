import TaxLaw.ReviewEvidence
import TaxLaw.MakerPriceTiming
import TaxLaw.TobaccoClearance

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open BusinessCreditsLaw (ProducerPrice excludedAdCharge actualMakerPrice taxableMakerPrice
  constructiveCase specialRetailer TobaccoMovement soldTobacco invoice4216)

inductive AdMedium where
  | radio | television | newspaper | magazine | outdoorSign | outdoorPoster | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Advertisement where
  price : ProducerPrice
  obtainedByPurchaserOrVendee : Bool
  articleNamed : Bool
  retailLocation : Bool
  medium : AdMedium
  deriving Repr, ToJson, FromJson

def localAd (a : Advertisement) :=
  a.obtainedByPurchaserOrVendee && a.articleNamed && a.retailLocation && a.medium != .other

def reviewedAdPrice (a : Advertisement) : ProducerPrice :=
  {a.price with qualifyingSeparateRefundableAd := a.price.qualifyingSeparateRefundableAd && localAd a}

def priceIsCoherent (p : ProducerPrice) :=
  p.invoice+p.extraPacking >= p.exciseAndEstablishedExclusions+p.includedLocalAd &&
    !(p.nonArmBelowFair && p.armsLength) && (!p.exclusiveRelatedChain || p.comparableToRetailer > 0)

def adValuation (a : Advertisement) : List (Norm Effect) :=
  let p := reviewedAdPrice a
  let valid := priceIsCoherent p
  [clause True False (.finding "Purchaser or subsequent vendee initiated or obtained ad" a.obtainedByPurchaserOrVendee),
   clause True False (.finding "Article and retail location identified" (a.articleNamed && a.retailLocation)),
   clause True False (.finding "Statutorily listed medium" (a.medium != .other)),
   clause True False (.finding "Local advertising under sections 4216(e) and 6416(b)(1)" (localAd a)),
   clause (!valid) False (.missing "Reconciled invoice and price components."),
   clause valid False (.units "excludable charge cents" (excludedAdCharge p)),
   clause valid False (.units "price after advertising, cents" (actualMakerPrice p))]

def newspaperAd : Advertisement := ⟨invoice4216.price,true,true,true,.newspaper⟩
def advertising : Rule := rule adValuation newspaperAd

theorem no_exclusion_for_unlisted_media (a : Advertisement) (h : a.medium = .other) :
    excludedAdCharge (reviewedAdPrice a) = 0 := by
  simp [reviewedAdPrice,localAd,h,excludedAdCharge]

theorem price_refund_and_locality :
    excludedAdCharge (reviewedAdPrice newspaperAd) = 400 ∧
    excludedAdCharge (reviewedAdPrice {newspaperAd with retailLocation := false}) = 0 ∧
    excludedAdCharge (reviewedAdPrice {newspaperAd with price := {invoice4216.price with reachedFollowingMay := true}}) = 100 :=
  by decide +kernel

structure CigarInvoice where
  tobacco : TobaccoMovement
  comparables : ProducerPrice
  deriving Repr, ToJson, FromJson

def largeCigar (t : TobaccoMovement) :=
  match t.lot.item with
  | .roll r _ => !TobaccoLaw.small r && !TobaccoLaw.usCigarette r
  | _ => false

-- Section 5702(l) supplies its own additions and exclusions.
-- The section 4216(b) constructive-price rules apply to that base.
def largeCigarPrice (q : CigarInvoice) : Option Nat := do
  let t := q.tobacco
  let .roll r _ := t.lot.item | none
  guard (largeCigar t)
  let p := {q.comparables with
    invoice := r.saleOrComparableCentsEach
    extraPacking := t.additionalPreparationCents
    exciseAndEstablishedExclusions := t.includedFederalCents+t.statedSalesCents
    qualifyingSeparateRefundableAd := false
    includedLocalAd := 0}
  let documented :=
    if specialRetailer p then p.highestOwnWholesale > 0
    else if !constructiveCase p then true
    else if p.exclusiveRelatedChain then p.affiliateRetailerPrice > 0 && p.comparableToDistributor > 0
    else p.affiliatedIndependentRetailersOnlyLowest?.isSome ||
      (if p.retail then p.highestMarketWholesale > 0 else p.ordinaryManufacturerPrice > 0)
  guard (priceIsCoherent p && documented)
  return taxableMakerPrice p

def statutoryCigarPrice (q : CigarInvoice) : List (Norm Effect) :=
  let applies := largeCigar q.tobacco
  let value := largeCigarPrice q
  let result := value.bind fun n =>
    (BusinessCreditsLaw.priceTobaccoMovement {q.tobacco with comparablePriceCents := some n}).bind (·.paired)
  [clause applies False (.reference "US:4216/b"),
   clause (applies && value.isNone) False (.missing "Valid price and applicable comparable wholesale values."),
   clause value.isSome False (.units "taxable price in cents per article" (value.getD 0)),
   clause result.isSome False (.ratio ((result.map (·.federalUnits)).getD 0) 10000000),
   clause (value.isSome && result.isNone) False (.missing "Applicable movement and tax year for the lot calculation.")]

def retailerCigars (limit : Nat) : CigarInvoice :=
  ⟨soldTobacco,{invoice := 100, retail := true, highestMarketWholesale := limit}⟩

def comparableCigar : Rule := rule statutoryCigarPrice (retailerCigars 85)

theorem actual_price_limits_retail_cigars :
    largeCigarPrice (retailerCigars 85) = some 85 ∧
    largeCigarPrice (retailerCigars 120) = some 100 ∧
    largeCigarPrice (retailerCigars 0) = none := by decide +kernel

inductive SaleParty where
  | privateParty | stateOrLocal | unitedStates
  deriving Repr, ToJson, FromJson, DecidableEq

inductive RegistrationRoute where
  | ordinary4221 | emergency4064 | redCross4293 | other4222d
  deriving Repr, ToJson, FromJson, DecidableEq

structure SaleRegister where
  transaction : BusinessCreditsLaw.SaleEvidence
  seller : SaleParty
  purchaser : SaleParty
  route : RegistrationRoute
  federalTaxFreeNotation : Bool
  stateOrLocalEvidence : Bool
  vendorRegistered : Option Bool
  vendeeRegistered : Option Bool
  deriving Repr, ToJson, FromJson

def registrationStatus (s : SaleRegister) (who : SaleParty) (registered : Bool) :=
  if s.route == .redCross4293 then registered
  else if who == .unitedStates then s.federalTaxFreeNotation
  else if who == .stateOrLocal then s.stateOrLocalEvidence
  else registered

def acceptedRegistration (s : SaleRegister) : Option Bool := do
  let q := s.transaction.supply
  guard (q.sale.valid && s.route != .other4222d &&
    (s.route != .emergency4064 || q.sale.stamp >= 19800310))
  let confirmed (who : SaleParty) (registered : Option Bool) (ordinary : Bool) :=
    if s.route == .redCross4293 || (s.route == .emergency4064 && who == .privateParty)
    then registered else some (registrationStatus s who ordinary)
  let seller ← confirmed s.seller s.vendorRegistered q.sellerRegisteredOrExcepted
  let buyer ← confirmed s.purchaser s.vendeeRegistered q.firstRegisteredOrExcepted
  return seller && buyer && (s.route != .ordinary4221 || q.resaleIfAnySecondRegisteredOrExcepted)

def registrationProof (s : SaleRegister) : List (Norm Effect) :=
  let tested := acceptedRegistration s
  let federal := s.seller == .unitedStates || s.purchaser == .unitedStates
  [clause (federal && s.route != .redCross4293 && tested.isSome) False
      (.duty "Furnish an order or document showing the chapter 32 tax-free purchase."),
   clause (s.route == .redCross4293) False (.duty "Register both parties to the exclusive-use sale."),
   clause (s.route == .emergency4064 && tested.isSome) False
      (.duty "Apply the extended registration requirements and government exceptions."),
   clause (s.route == .other4222d) False
      (.right "Secretary may extend registration to the enumerated exemptions by regulation."),
   clause tested.isNone False (.missing "Applicable exemption, valid date, and affirmative registrations for extended rules."),
   clause tested.isSome False (.finding "Registration or statutory substitute accepted" (tested == some true)),
   clause (tested == some true) False (.duty "Determine the underlying exemption separately.")]

def registerExample : SaleRegister :=
  ⟨BusinessCreditsLaw.exportedSupply,.privateParty,.privateParty,.ordinary4221,false,false,none,none⟩
def federalRegistration : Rule := rule registrationProof registerExample

theorem red_cross_and_federal_notation :
    let q := {registerExample with federalTaxFreeNotation := true}
    registrationStatus q .unitedStates false = true ∧
    registrationStatus {q with route := .redCross4293} .unitedStates false = false ∧
    registrationStatus registerExample .unitedStates true = false ∧
    acceptedRegistration registerExample = some true := by decide +kernel
end TaxLaw.ReviewCorporate

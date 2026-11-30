import TaxLaw.BuyerLocation
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

def locationStart (isOperative : Bool) : List (Norm LocationEffect) :=
  [clause isOperative False (.instruction "Operative January 1, 2027.")]
def physicalSaleRows (key : String) (x : SaleLocationFacts) : Plan LocationEffect :=
  ⟨key,[[clause (GoodsLaw.inEdition false x.date && physicalSubject x.subject)
      False (locationEffect x.physicalAtSale)]]⟩
def siteByRank (x : SaleLocationFacts) (active earlier : Bool) (k : AddressUse) :
    List (Norm LocationEffect) :=
  let get := addressTier earlier (if earlier then x.beforeSale else x.uponSale)
  [clause (active && !(get k).isEmpty) (k ≠ firstLocalTier get) (rankedLocation get)]
def newSaleLocationRows (key : String) (x : SaleLocationFacts) : Plan LocationEffect :=
  let now := GoodsLaw.inEdition true x.date
  let media := digitalSubject x.subject && soldOnMedia x.subject
  let remote := now && electronicSubject x.subject
  let situs := electronicLocation x
  let records := remote && useBuyerRecords x
  let multiple := records && x.uponSale.length > 1
  let earlier := records && x.uponSale.isEmpty
  let physical := locationEffect x.physicalAtSale
  ⟨key,[
    [clause (now && (physicalSubject x.subject || electronicSubject x.subject))
       (media || electronicSubject x.subject) physical],
    [clause (now && media) False physical],
    [clause (remote && permittedPremises x) False situs],
    [clause (records && situs != .outsideCalifornia) False situs],
    [clause multiple False (.instruction "Rank only California addresses given at consummation.")],
    siteByRank x multiple false .billing,
    siteByRank x multiple false .shippingOrDelivery,
    siteByRank x multiple false .paymentInstrumentMail,
    siteByRank x multiple false .mailing,
    [clause earlier False (.instruction "Rank the most recent earlier California address in each class.")],
    siteByRank x earlier true .billing,
    siteByRank x earlier true .shippingOrDelivery,
    siteByRank x earlier true .paymentInstrumentMail,
    siteByRank x earlier true .mailing,
    [clause (remote && situs == .outsideCalifornia) False .outsideCalifornia],
    locationStart now]⟩
def locationNeedsReview : Option LocationEffect → Bool
  | some (.review _) => true
  | _ => false
def digitalUseRows (key : String) (x : SaleLocationFacts) : Plan LocationEffect :=
  let used := x.useEvent.any (fun e => GoodsLaw.inEdition true e.date)
  let here := x.useEvent.bind rightLocation
  let digital := digitalSubject x.subject
  let unknown := !x.date.valid || x.date.year < 2027 ||
    x.useEvent.any (fun e => civilDay e.date < civilDay x.date) ||
    locationNeedsReview (stateSaleLocation x)
  ⟨key,[
    [clause (used && digital) False (locationEffect here)],
    [clause (presumedForCalifornia x) False
       (.instruction "Presume purchase for storage, use or other consumption in California."),
     clause (used && digital && here.isSome && unknown) False
       (.review "Verify purchase date, sale situs and any pre-2027 purchase before applying the presumption.")],
    locationStart (GoodsLaw.inEdition true x.date || used)]⟩
def retailerAddressEffortRows (key : String) (x : SaleLocationFacts) : Plan LocationEffect :=
  let now := GoodsLaw.inEdition true x.date
  ⟨key,[
    [clause (relievedDigitalRetailer x) False
       (.instruction "Retailer relieved of both sales-tax liability and use-tax collection."),
     clause (now && x.sellerIsRetailer && electronicSubject x.subject &&
        locationNeedsReview (stateSaleLocation x)) False (electronicLocation x)],
    locationStart now]⟩
def localDigitalSaleRows (key : String) (x : SaleLocationFacts) : Plan LocationEffect :=
  ⟨key,[[clause (retailDigitalLocation x).isSome False (electronicLocation x)],
    locationStart (GoodsLaw.inEdition true x.date)]⟩
theorem digital_local_uses_state_site (k : String) (x : SaleLocationFacts)
    (r : LocationEffect) (h : retailDigitalLocation x = some r) :
    claimAt (decidePlan (localDigitalSaleRows k x)) 0 0 = some (.enacted r) := by
  have t : electronicLocation x = r := by
    unfold retailDigitalLocation at h
    split at h <;> simp_all
  simp [localDigitalSaleRows,claimAt,decidePlan,judge,clause,h,t]
theorem unresolved_address_and_lower_rank :
    let x := {digitalDeliveryExample with uponSale :=
      [⟨.billing,some 10,1⟩,⟨.billing,some 20,2⟩,⟨.mailing,some 30,3⟩]}
    locationNeedsReview (retailDigitalLocation x) ∧
    ¬relievedDigitalRetailer x ∧
    claimAt (decidePlan (newSaleLocationRows "6010.5" x)) 8 0 = some .excepted :=
  by decide +kernel
end TaxLaw.StateProcedureLaw

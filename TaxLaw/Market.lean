import TaxLaw.RetailBase

namespace TaxLaw.Retail
open California California.Sales Lean

/-- Disjoint categories of tangible-property sales in cents. They include
    exempt sales. Own includes direct or facilitated (but not both for the
    same sale). Add all related persons within §267(b) and regulations. -/
structure Volume where
  own : Nat
  related : Nat
  throughMarketplace : Nat
  deriving Repr, ToJson, FromJson

def Volume.sum (v : Volume) := v.own + v.related + v.throughMarketplace

structure Years where
  prior : Volume
  beforeThisSale : Volume
  deriving Repr, ToJson, FromJson

def reaches (y : Years) (newSale : Nat := 0) :=
  economicNexusCents y.prior.sum (y.beforeThisSale.sum + newSale)

theorem begin_after_crossing (y : Years) (s : Nat)
    (a : y.prior.sum ≤ 50000000) (b : y.beforeThisSale.sum ≤ 50000000)
    (c : y.beforeThisSale.sum + s > 50000000) :
    reaches y = false ∧ reaches y s = true := by
  simp [reaches, economicNexusCents, c, Nat.not_lt.mpr a, Nat.not_lt.mpr b]

inductive Representative where
  | none | agent
  | onlyTradeShows (daysInAny12Months priorYearNetCents : Nat) (saleOrOrderThere : Bool)
  deriving Repr, ToJson, FromJson

def representative : Representative → Bool
  | .none => false
  | .agent => true
  | .onlyTradeShows days net there => there || days > 15 || net > 10000000

theorem show_exception (days net : Nat) (there : Bool) :
    representative (.onlyTradeShows days net there) = false ↔
      there = false ∧ days ≤ 15 ∧ net ≤ 10000000 := by
  simp [representative, and_assoc]

structure Nexus where
  stateDeliveries : Years
  inOrDeliveredState : Years
  officeOrPlace : Bool
  representative : Representative
  otherEstablishedStateDuty : Bool
  engagedInAllApplicableDistricts : Bool
  participatesOrDeliversInDistrict : Bool
  registeredVoluntarily : Bool
  deriving Repr, ToJson, FromJson

def stateNexus (n : Nexus) :=
  n.officeOrPlace || representative n.representative || n.otherEstablishedStateDuty ||
    reaches n.stateDeliveries

def districtDuty (n : Nexus) :=
  (n.engagedInAllApplicableDistricts || reaches n.inOrDeliveredState) &&
    n.participatesOrDeliversInDistrict

theorem district_requires_connection (n : Nexus)
    (h : n.participatesOrDeliversInDistrict = false) : districtDuty n = false := by
  simp [districtDuty, h]

inductive Channel where
  | communication | infrastructure | virtualCurrency | development
  deriving Repr, ToJson, FromJson

inductive Task where
  | payment | fulfillment | listing | pricing | branding | order | service
  deriving Repr, ToJson, FromJson

structure DeliveryNetwork where
  onlineLocalPickup : Bool
  localUnrelatedMerchant : Bool
  neitherFreightMailNorPosted : Bool
  distanceFeet : Nat
  election : Bool
  deriving Repr, ToJson, FromJson

def excludedNetwork (d : DeliveryNetwork) :=
  d.onlineLocalPickup && d.localUnrelatedMerchant && d.neitherFreightMailNorPosted &&
    d.distanceFeet ≤ 75*5280 && !d.election

theorem delivery_election (d : DeliveryNetwork) (e : d.election = true) :
    excludedNetwork d = false := by simp [excludedNetwork, e]

structure Marketplace where
  agreementForConsideration : Bool
  operatedBySelfOrRelated : Bool
  channels : List Channel
  tasks : List Task
  merelyAdvertisesAndRefers : Bool
  delivery : Option DeliveryNetwork
  registeredOrRequiredIndependently : Bool
  nexus : Nexus
  saleOfUnrelatedSeller : Bool
  sellerMisinformationCausedUnderpayment : Bool
  departmentAcceptsShowingOfReasonableEffort : Bool
  deriving Repr, ToJson, FromJson

def facilitator (m : Marketplace) :=
  m.agreementForConsideration && m.operatedBySelfOrRelated &&
  !m.channels.isEmpty && !m.tasks.isEmpty && !m.merelyAdvertisesAndRefers &&
  !m.delivery.any excludedNetwork

def relieved (m : Marketplace) :=
  m.saleOfUnrelatedSeller && m.sellerMisinformationCausedUnderpayment &&
    m.departmentAcceptsShowingOfReasonableEffort

def marketplaceRetailer (m : Marketplace) :=
  facilitator m && (m.registeredOrRequiredIndependently || stateNexus m.nexus ||
    m.nexus.registeredVoluntarily) && !relieved m

theorem mere_referral (m : Marketplace) (h : m.merelyAdvertisesAndRefers = true) :
    marketplaceRetailer m = false := by simp [marketplaceRetailer, facilitator, h]

theorem liability_shift (m : Marketplace) (h : relieved m = true) :
    marketplaceRetailer m = false := by simp [marketplaceRetailer,h]

theorem no_related_relief (m : Marketplace) (h : m.saleOfUnrelatedSeller = false) :
    relieved m = false := by simp [relieved, h]

/-- The state and local component and district components are rounded to
    one total cent. The other-state use credit is proportional. -/
def stateShare (r : Receipt) : Nat :=
  let base := r.baseCents*statewide - r.partialBaseCents*39375
  let total := r.baseCents*r.ratePPM - r.partialBaseCents*39375
  if total = 0 then 0 else min r.netCents ((r.netCents*base + total/2)/total)

def collect (net localPart : Nat) (state district : Bool) :=
  let base := min net localPart
  (if state then base else 0) + (if district then net-base else 0)

theorem collection_bounds (net base : Nat) (state district : Bool) :
    collect net base state district ≤ net ∧
    collect net base true true = net ∧ collect net base false false = 0 := by
  cases state <;> cases district <;> simp [collect] <;> omega

inductive Situs where
  /-- No cross-district delivery or place-of-sale exception. -/
  | soldAndTakenHere
  /-- Purchase outside CA from a retailer, for use in the stated district. -/
  | purchasedOutsideUsedHere
  deriving Repr, ToJson, FromJson, DecidableEq

structure Transaction2025 where
  date : Date
  location : Location
  site : Situs
  price : Price
  goods : Goods
  seller : Nexus
  platform : Option Marketplace
  /-- Amount of this sale included in the two sales tests, respectively. -/
  deliveryCountedCents : Nat
  inOrDeliveredCountedCents : Nat
  /-- §6406 qualifying sales/use tax paid on the same property before CA use. -/
  paidToOtherState : Nat
  /-- Payment to California or a valid receipt discharging tax under §6202. -/
  dischargedUseCents : Nat
  deriving Repr, ToJson, FromJson

structure Duty where
  tax : Receipt
  sellerIsPlatform : Bool
  retailerSalesLiability : Nat
  requiredUseCollection : Nat
  buyerUseOutstanding : Nat
  stateEconomicAfter : Bool
  districtEconomicAfter : Bool
  deriving Repr, ToJson

def duties (r : Receipt) (t : Transaction2025) : Duty :=
  let isMarket := t.platform.any marketplaceRetailer
  let n := if isMarket then (t.platform.map Marketplace.nexus).getD t.seller else t.seller
  let sale := t.site == .soldAndTakenHere
  let state := stateNexus n || n.registeredVoluntarily || isMarket
  let due := collect r.netCents (stateShare r) state (districtDuty n)
  ⟨r, isMarket, if sale then r.netCents else 0, if sale then 0 else due,
   if sale then 0 else r.netCents-t.dischargedUseCents,
   reaches n.stateDeliveries t.deliveryCountedCents,
   reaches n.inOrDeliveredState t.inOrDeliveredCountedCents⟩

theorem discharge (r : Receipt) (t : Transaction2025)
    (h : t.site = .purchasedOutsideUsedHere) (paid : t.dischargedUseCents ≤ r.netCents) :
    let x := duties r t
    x.buyerUseOutstanding + t.dischargedUseCents = r.netCents ∧
      x.retailerSalesLiability = 0 := by simp [duties, h]; omega

theorem no_duplicate_tax (r : Receipt) (t : Transaction2025) (h : t.site = .soldAndTakenHere) :
    let x := duties r t
    x.retailerSalesLiability = r.netCents ∧ x.requiredUseCollection = 0 ∧
    x.buyerUseOutstanding = 0 := by simp [duties, h]

def validNexus (n : Nexus) :=
  n.stateDeliveries.prior.sum ≤ n.inOrDeliveredState.prior.sum &&
    n.stateDeliveries.beforeThisSale.sum ≤ n.inOrDeliveredState.beforeThisSale.sum

def calculate (t : Transaction2025) : Except String Duty := do
  if !validNexus t.seller || t.platform.any (fun m => !validNexus m.nexus) ||
      t.deliveryCountedCents > t.inOrDeliveredCountedCents then
    throw "Review separate delivery and in-or-delivered sales totals"
  let p := t.price
  if p.cashDiscountTaken > salePrice {p with cashDiscountTaken := 0} then
    throw "Discount exceeds consideration"
  let kind := if t.site == .soldAndTakenHere then Kind.retailSale else Kind.taxableUse
  let resolved ← treatment t.date t.goods
  let r ← compute ⟨t.date,t.location,kind,salePrice p,resolved,t.paidToOtherState⟩
  if t.dischargedUseCents > r.netCents || (kind == .retailSale && t.dischargedUseCents > 0) then
    throw "Receipt exceeds use tax or is for a sale"
  return duties r t
end TaxLaw.Retail

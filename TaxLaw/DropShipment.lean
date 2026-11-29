import TaxLaw.RetailSupply
namespace TaxLaw.Shops
open SourceReading Lean Retail California.Sales
inductive EvidenceAtDelivery where
  | establishEngagedCustomer | establishFacilitatedRetail
  | directResaleForm (timelyGoodFaithAndComplete : Bool)
  | customerForm (timelyGoodFaithPermit : Bool)
  | customerNoPermit (timelyGoodFaithReason useAccountOrPlatformDetail : Bool)
  | none
def rebutted : EvidenceAtDelivery → Bool
  | .establishEngagedCustomer | .establishFacilitatedRetail => true
  | .directResaleForm p | .customerForm p => p
  | .customerNoPermit a b => a && b
  | .none => false

structure Supplier where
  aliasNo : Nat
  engagedInState : Bool
  invoiceCents : Nat
  deriving DecidableEq, Repr, ToJson, FromJson
def firstEngaged (xs : List Supplier) := xs.find? Supplier.engagedInState
def settledRole (v : Movement) (trueRetailer : Bool) (upstream : List Supplier) :=
  (consumerSale v,if consumerSale v && trueRetailer then (firstEngaged upstream).map Supplier.aliasNo else none,
   if enhanced v v.qualifiedOffenseConvictionSeller then v.qualifiedOffenseConvictionSeller.map deficiencyDay else none)
def retailSale : Article "CA:6007" :=
  ⟨direct (fun q : Movement × Bool × List Supplier => q.1.day.valid)
     (fun (m,shop,chain) => settledRole m shop chain)⟩
theorem first_supplier (xs : List Supplier) (v : Supplier) (here : v.engagedInState) :
    firstEngaged (v::xs) = some v := by simp [firstEngaged,here]

inductive Measure where
  | actual | standardTen
  | documentedLower (bp : Nat) (accuratelyReflectsRetail : Bool)
  | audit (earlierBP recentBP : Nat) (materialChange futurePeriod : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson
def markup : Measure → Option Nat
  | .actual => none
  | .standardTen => some 1000
  | .documentedLower b verified => if verified && b < 1000 then some b else none
  | .audit a b changed future =>
      some (min 1000 (if future || changed then b else min a b))
def dropBase (courtesy : Bool) (retail wholesale : Nat) (which : Measure) :=
  if which == .actual then some retail else if courtesy then none
  else (markup which).map (fun bp => wholesale + (wholesale*bp+5000)/10000)
theorem no_vehicle_proxy (retail wholesale : Nat) (x : Measure) (preset : x ≠ .actual) :
    dropBase true retail wholesale x = none := by simp [dropBase,preset]

inductive Role where
  | resale | seller | market | supplier (aliasNo : Nat) | buyer
  deriving Repr, DecidableEq, ToJson
structure Order where
  date : Date
  area : Location
  levy : Kind
  shopEngaged : Bool
  platform : Option Marketplace
  retailCents : Nat
  goods : Goods
  deliveryChainFromShop : List Supplier
  basis : Measure
  domesticDeliveryOrdinaryGoodsAllNexusCertificatesAndDistrictResolved : Bool
  deriving Repr, ToJson, FromJson
def liable (o : Order) :=
  if o.platform.any marketplaceRetailer then Role.market
  else if o.shopEngaged then .seller
  else match firstEngaged o.deliveryChainFromShop with
    | none => .buyer
    | some w => .supplier w.aliasNo
theorem facilitator_first (p : Order) (platform : p.platform.any marketplaceRetailer) :
    liable p = .market := by simp [liable,platform]

structure Delivered where
  who : Role
  retailerCollectsUse : Bool
  tax : California.Sales.Receipt
  deriving DecidableEq, Repr, ToJson
def saleThrough (w : Order) : Except String Delivered := do
  let xs := w.deliveryChainFromShop
  if !w.domesticDeliveryOrdinaryGoodsAllNexusCertificatesAndDistrictResolved ||
     w.platform.any (fun q => !validNexus q.nexus || (engaged q && relieved q && !w.shopEngaged)) ||
     xs.isEmpty || xs.any (·.aliasNo == 0) || !(decide (xs.map Supplier.aliasNo).Nodup) then
    throw "Reconcile distinct suppliers in order, all registrations and evidence. No mixed district sourcing, other credits, exemptions outside goods, courtesy delivery or unresolved presumptions."
  let status ← treatment w.date w.goods
  let who := match w.goods with | .resale _ => Role.resale | _ => liable w
  if who == .buyer && w.levy != .taxableUse then throw "No engaged retailer, require a taxable use."
  let base ← match who with
    | .supplier _ => do
      let some q := firstEngaged xs | throw "Missing supplier"
      let some b := dropBase false w.retailCents q.invoiceCents w.basis | throw "Undocumented drop shipment markup"
      pure b
    | _ => pure w.retailCents
  let bill ← compute ⟨w.date,w.area,w.levy,base,status,0⟩
  return ⟨who,w.levy == .taxableUse && bill.netCents > 0 && who != .buyer,bill⟩
def parcel (first last : Bool) (basis := Measure.actual) : Order :=
  ⟨⟨2025,8,1⟩,.verifiedCity "Los Angeles" "Los Angeles",.taxableUse,false,none,150000,
    .ordinary,[⟨1,first,100000⟩,⟨2,last,80000⟩],basis,true⟩
def routed := {parcel true true .standardTen with platform := some Cases.market}
def auditParcel (changed future : Bool) := parcel true true (.audit 850 1100 changed future)
def exemptBuyer := {routed with goods := .resale ⟨true,true,true,true,true,true,true⟩}
theorem audit_does_not_reopen :
    dropBase false 150000 100000 (.audit 850 1100 false false) = some 108500 ∧
    dropBase false 150000 100000 (.audit 850 1100 false true) = some 110000 := by decide +kernel
end TaxLaw.Shops

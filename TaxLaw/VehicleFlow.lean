import TaxLaw.Registration
import TaxLaw.RetailChecks

namespace TaxLaw.VehicleFlow
open Lean Transport Registration SourceReading

-- §6202. Do not count the same amount paid to the state and
-- discharged by a receipt twice. The broker's own debt can arise
-- even if the purchaser does not retain the broker's receipt.
structure Settlement where
  useDue : Nat
  distinctStatePayment : Nat
  separateValid6203ReceiptTax : Nat
  vesselOrAircraftThroughBroker : Bool
  collectedByBrokerAsTax : Nat
  paidToBrokerAndRetainedReceipt : Bool

def brokerRelease (x : Settlement) :=
  x.vesselOrAircraftThroughBroker && x.paidToBrokerAndRetainedReceipt && x.collectedByBrokerAsTax > 0

def brokerDebt (x : Settlement) := if x.vesselOrAircraftThroughBroker then x.collectedByBrokerAsTax else 0

def obligations (x : Settlement) :=
  (if brokerRelease x then 0 else x.useDue-x.distinctStatePayment-x.separateValid6203ReceiptTax,brokerDebt x)

theorem broker_receipt (x : Settlement) (h : x.vesselOrAircraftThroughBroker = true)
    (c : 0 < x.collectedByBrokerAsTax) :
    (obligations x).2 = x.collectedByBrokerAsTax ∧
    (x.paidToBrokerAndRetainedReceipt → (obligations x).1 = 0) := by
  simp [obligations,brokerRelease,brokerDebt,h,c]; grind

def useLiability : Article "CA:6202" :=
  ⟨checked (fun _ => true) brokerRelease
    (fun x => (x.useDue-x.distinctStatePayment-x.separateValid6203ReceiptTax, brokerDebt x))
    (fun x => (0,brokerDebt x)) obligations (by intro x _; unfold obligations; split <;> rfl)⟩

def debt (required excessAsTax returned : Nat) := required + (excessAsTax-returned)

def retailDebt : Article "CA:6204" :=
  ⟨direct (fun _ => true) (fun x : Nat × Nat × Nat => debt x.1 x.2.1 x.2.2)⟩

-- §6406 (the pre-2027 version). Use exact shares. For a zero
-- total no credit arises. No rounding is imposed on distribution.
structure Interstate where
  chapter3 : Nat
  local1point5 : Nat
  district1point6 : Nat
  other37021 : Nat
  sameItemTaxOrReimbursementPaidBeforeUse : Nat
  caPeriodicMeasure : Bool
  priorLeasePeriodsAmongPaid : Nat

def total (x : Interstate) := x.chapter3 + x.local1point5 + x.district1point6 + x.other37021

structure Share where
  allowed : Nat
  denominator : Nat
  chapter3 : Nat
  local1point5 : Nat
  district1point6 : Nat
  other37021 : Nat
  deriving DecidableEq

def distribute (x : Interstate) (paid : Nat) : Share :=
  let a := min (total x) paid
  ⟨a,max 1 (total x),a*x.chapter3,a*x.local1point5,a*x.district1point6,a*x.other37021⟩

def eligible (x : Interstate) :=
  x.sameItemTaxOrReimbursementPaidBeforeUse - (if x.caPeriodicMeasure then x.priorLeasePeriodsAmongPaid else 0)

theorem allocation_preserves_credit (x : Interstate) (paid : Nat) :
    let a := distribute x paid
    a.chapter3 + a.local1point5 + a.district1point6 + a.other37021 = a.allowed * a.denominator ∧
      a.allowed + California.Sales.afterOtherTax (total x) paid = total x := by
  simp only [distribute,California.Sales.afterOtherTax,← Nat.mul_add]
  change min (total x) paid * total x = _ ∧ _
  constructor
  · by_cases h : total x = 0
    · simp [h]
    · rw [Nat.max_eq_right (by omega : 1 ≤ total x)]
  · omega

def interstate : Article "CA:6406" :=
  ⟨checked (fun _ => true) (·.caPeriodicMeasure)
    (fun x => distribute x x.sameItemTaxOrReimbursementPaidBeforeUse)
    (fun x => distribute x (x.sameItemTaxOrReimbursementPaidBeforeUse - x.priorLeasePeriodsAmongPaid))
    (fun x => distribute x (eligible x)) (by intro x _; unfold eligible; split <;> simp)⟩

structure Buyer where
  related : Related
  enterprise : Transfer
  dateFirstUseAndSale : California.Date
  place : California.Sales.Location
  price : Retail.Price
  filing : Application
  verifiedLocalOutrightTransferUsePriceAndNoOtherExceptions : Bool
  deriving Repr, ToJson, FromJson

def chapter (t : Transaction) :=
  [Chapter.registered,.identified,.undocumented].find? (trigger t)

def stampDate (y : Nat) : California.Date := ⟨y/10000, y/100%100,y%100⟩

structure Bill where
  taxableEvent : Option California.Sales.Kind
  retailer : Retailer
  exempt6281 : Bool
  exempt6285 : Bool
  exemptFromSalesOnly : Bool
  bill : California.Sales.Receipt
  sellerSalesCents : Nat
  purchaserUseCents : Nat
  firstPayableStamp : Option Nat
  route : Option Purchaser
  deriving DecidableEq, Repr, ToJson

def event (x : Buyer) : Option California.Sales.Kind :=
  let t := x.related.sale
  if exempt85 x.related || qualifyingTransfer t.asset x.enterprise then none
  else if exempt82 t || exempt83 t then some .taxableUse else some .retailSale

def summarize (x : Buyer) (q : California.Sales.Receipt) : Bill :=
  let t := x.related.sale
  let k := event x
  let use := k == some .taxableUse
  ⟨k,who t,qualifyingTransfer t.asset x.enterprise,exempt85 x.related,exempt82 t || exempt83 t,
   q,if k == some .retailSale then q.netCents else 0, if use then q.netCents else 0,
   if use then some x.dateFirstUseAndSale.stamp else none,
   if use && (chapter t).isSome then some (payable (t,x.filing)) else none⟩

theorem exclusive_charge (x : Buyer) (q : California.Sales.Receipt) :
    let t := summarize x q
    t.sellerSalesCents + t.purchaserUseCents = (if (event x).isSome then q.netCents else 0) ∧
    (t.sellerSalesCents = 0 ∨ t.purchaserUseCents = 0) := by
  unfold summarize
  cases event x with
  | none => simp
  | some k => cases k <;> simp

-- Specific local car, off-highway vehicle and vessel transactions.
-- Unclassified vehicles, mobilehome valuations, leases, brokers,
-- first interstate use and special district sourcing need review.
def calculate (x : Buyer) : Except String Bill := do
  let t := x.related.sale
  if !x.verifiedLocalOutrightTransferUsePriceAndNoOtherExceptions || !t.retail || !t.inCA || t.lease ||
    !(t.asset == .vehicle true false false || t.asset == .vehicle false true false || craft t.asset) ||
    t.brokerCollectsSalesTaxReimbursementBetweenPrivateParties || t.throughLicensedDealerWhoGaveNotice ||
    x.filing.submittedStamp.any (fun n => !(stampDate n).valid || n < x.dateFirstUseAndSale.stamp) then
    throw "Review classification, broker, valuation, sales/use dates, situs or other exemptions"
  if x.price.cashDiscountTaken > Retail.salePrice {x.price with cashDiscountTaken := 0} then
    throw "Discount exceeds consideration"
  let k := event x
  let q ← California.Sales.compute ⟨x.dateFirstUseAndSale,x.place,k.getD .retailSale,
      Retail.salePrice x.price,if k.isNone then .otherExemptionEstablished else .ordinary,0⟩
  if x.filing.unpaidWhenRequired > q.netCents then throw "Unpaid amount exceeds tax on this transaction"
  return summarize x q

structure Notice where
  qualifiesAtTest : Bool
  revocationAvailable : Bool
  route : Route
  stateAndDistrictCents : Nat
  deriving DecidableEq, Repr, ToJson

def dealer (s : Submission) : Except String Notice := do
  let d := s.dealer
  let e := s.exemption
  if !(stampDate d.saleStamp).valid2025 || !covered s || irregular s ||
      e.below1000InYearBeginningOnOrAfterEffectiveDate ||
      [s.reportingBegan,start d,d.firstLicenseStamp,e.eligibilityStamp].any (fun v => !(stampDate v).valid) ||
      s.reportingBegan > d.saleStamp || e.eligibilityStamp > d.saleStamp ||
      s.filing.submittedStamp.any (fun v => !(stampDate v).valid || v < d.saleStamp) then
    throw "Review dealer class, date, schedule, exemptions or notice"
  return ⟨mayGrant e,mayRevoke e,route s,s.salesTax+s.districtUseTax⟩

def car (older : Nat) : Buyer :=
  let t : Transaction := ⟨.vehicle true false false,true,true,false,false,false,false,false,false,false,false⟩
  ⟨⟨t,.siblings true older 16,none⟩,⟨false,false⟩,⟨2025,8,1⟩,.verifiedCity "Los Angeles" "Los Angeles",
    {money := 2000000},⟨some 20250805,false,0,false⟩,true⟩

set_option maxRecDepth 100000
theorem car_transfer :
    ((calculate (car 17)).toOption.map fun t => (t.exempt6285,t.bill.netCents)) = some (true,0) ∧
    ((calculate (car 18)).toOption.map fun t =>
      (t.sellerSalesCents,t.purchaserUseCents,t.route.map (·.purchaserPays))) =
        some (0,195000,some .motorVehicles) := by decide +kernel

end TaxLaw.VehicleFlow

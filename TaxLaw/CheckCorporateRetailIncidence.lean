import TaxLaw.CheckCorporateRetailActors

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

/-- The invoice is one sale or purchase of tangible property. The
    consumption date can differ from its purchase date. -/
structure Invoice where
  vendor : Vendor
  mostRetailSalesInRelevantTwelveMonthsIncludingFiduciarySales : Nat
  additionalRetailerDesignationBySection : Option String
  firstTaxableActOfConsumption : Date
  purchasedForCalifornia : Bool
  otherConsumptionHere : Bool
  purchaserEstablishedInclusionInSalesTaxMeasureToBoard : Bool
  grossReceipts6012 : Nat
  purchasePrice6011 : Nat
  deriving Repr, ToJson, FromJson

def ascertainRetailer (t : Invoice) :=
  let v := t.vendor
  (vendorFindings v).namedRetailer != .noRetailerHere || transferorLiable v.exchange ||
    (GoodsLaw.listedPersons.contains v.work.actor &&
      2 < t.mostRetailSalesInRelevantTwelveMonthsIncludingFiduciarySales) ||
    t.additionalRetailerDesignationBySection.isSome

def WithRetailer (t : Invoice) :=
  let v := t.vendor
  OrdinarySeller v ∨ v.newspaperDeliveryForPublisherOrDistributor ∨
    (MayDesignate v ∧ v.agentOrder.boardTreatsSourceAsRetailer) ∨ Delivery v.exchange ∨
    (v.work.actor ∈ GoodsLaw.listedPersons ∧
      3 ≤ t.mostRetailSalesInRelevantTwelveMonthsIncludingFiduciarySales) ∨
    ∃ sectionNumber, t.additionalRetailerDesignationBySection = some sectionNumber

theorem multiple_capacities (t : Invoice) :
    ascertainRetailer t ↔ WithRetailer t := by
  have named := ((designated_or_actual t.vendor _).mp rfl).1
  unfold ascertainRetailer WithRetailer
  simp [charge_deliverer, Nat.lt_iff_add_one_le,Option.isSome_iff_exists]
  cases e : (vendorFindings t.vendor).namedRetailer <;>
    simp_all [Identity] <;> grind

/-- Recompute storage from the supplier's capacities on the evidence
    for this return. The stand-alone §6008 question accepts that fact. -/
def purchaseRecord (t : Invoice) :=
  let x := t.vendor.exchange
  {x with activity := {x.activity with purchasedFromRetailer := ascertainRetailer t}}

def consume (t : Invoice) :=
  let x := purchaseRecord t
  held x || used x || (t.otherConsumptionHere && tpp x.property)

def Consumed (t : Invoice) :=
  let x := purchaseRecord t
  (Physical x.property ∧ t.otherConsumptionHere) ∨ Used x ∨ Held x

theorem act_in_california (t : Invoice) : consume t ↔ Consumed t := by
  have h := ownership_or_possession (purchaseRecord t)
  simp [consume,Consumed,h.1,h.2,fixtures_and_lines]
  grind

def sameMeasure (t : Invoice) :=
  t.purchaserEstablishedInclusionInSalesTaxMeasureToBoard &&
    !t.vendor.exchange.activity.lesseeHasPossessionOrExercisesRightHere

def AlreadyInSales (t : Invoice) :=
  ¬t.vendor.exchange.activity.lesseeHasPossessionOrExercisesRightHere ∧
    t.purchaserEstablishedInclusionInSalesTaxMeasureToBoard

theorem commercial_lease_exception (t : Invoice) : sameMeasure t ↔ AlreadyInSales t := by
  simp [sameMeasure,AlreadyInSales,and_comm]

def effectiveOn (sale : Bool) (t : Invoice) :=
  if sale then t.vendor.exchange.day else t.firstTaxableActOfConsumption

def clearDates (sale : Bool) (t : Invoice) :=
  tradeDates t.vendor.exchange && salesYear (effectiveOn sale t) &&
    t.vendor.exchange.day.stamp ≤ (effectiveOn sale t).stamp &&
    t.additionalRetailerDesignationBySection.all (fun citation => !citation.trimAscii.isEmpty)

def invoiceGap := "Transaction and 2025 sale or consumption dates, capacity and legal authority of any substitute retailer"

def useRelief (t : Invoice) : Outcome Bool :=
  requireFacts (clearDates false t) invoiceGap (exception (consume t && sameMeasure t))

def NoDuplicateUse (t : Invoice) (y : Outcome Bool) :=
  Supported (clearDates false t) invoiceGap (Exception (AlreadyInSales t ∧ Consumed t) y) y

theorem prior_sales_measure (t : Invoice) (y : Outcome Bool) :
    useRelief t = y ↔ NoDuplicateUse t y := by
  apply supported Iff.rfl
  apply exceptions
  simp [commercial_lease_exception,act_in_california,and_comm]

def bookstoreInvoice : Invoice :=
  ⟨bookseller,1400,none,bookstore.day,true,false,true,3200,3200⟩

def buyerProof := rule NoDuplicateUse useRelief prior_sales_measure bookstoreInvoice

inductive Layer where
  | base | realignment | reserve | additionalDiesel
  deriving Repr, DecidableEq

def timelyPurchase (k : Layer) (t : Invoice) :=
  let bought := t.vendor.exchange.day
  match k with
  | .base => bought.stamp ≥ 19350701 && t.purchasedForCalifornia
  | .realignment => bought.stamp ≥ 19910715 && t.purchasedForCalifornia
  | .reserve => bought.stamp ≥ 19910715 && bought.year != 2001
  | .additionalDiesel => true

def PurchaseTests (t : Invoice) : Layer → Prop
  | .base => t.purchasedForCalifornia ∧ 19350701 ≤ t.vendor.exchange.day.stamp
  | .realignment => t.purchasedForCalifornia ∧ 19910715 ≤ t.vendor.exchange.day.stamp
  | .reserve => t.vendor.exchange.day.year ≠ 2001 ∧ 19910715 ≤ t.vendor.exchange.day.stamp
  | .additionalDiesel => True

def localRetail (t : Invoice) :=
  ascertainRetailer t && soldAtRetail t.vendor.exchange &&
    GoodsLaw.inState t.vendor.exchange.physicalLocationWhenTransferred

def localUse (k : Layer) (t : Invoice) :=
  consume t && (k == .additionalDiesel ||
    (ascertainRetailer t && conveyance true t.vendor.exchange && timelyPurchase k t))

def RetailHere (t : Invoice) :=
  t.vendor.exchange.physicalLocationWhenTransferred.insideExteriorLimits ∧
    Retail t.vendor.exchange ∧ WithRetailer t

def WithinUse (t : Invoice) (k : Layer) :=
  Consumed t ∧ (k ≠ .additionalDiesel →
     WithRetailer t ∧ Conveyance true t.vendor.exchange ∧ PurchaseTests t k)

theorem in_state_and_in_time (t : Invoice) (k : Layer) :
    (localRetail t ↔ RetailHere t) ∧ (localUse k t ↔ WithinUse t k) := by
  have dates : timelyPurchase k t ↔ PurchaseTests t k := by
    cases k <;> simp [timelyPurchase,PurchaseTests,and_comm]
  simp [localRetail,RetailHere,GoodsLaw.inState,multiple_capacities,disposing_of_goods,
        localUse,WithinUse,act_in_california,transfer_or_lease,dates]
  grind

def actualMeasure (sale : Bool) (t : Invoice) :=
  if transferorLiable t.vendor.exchange || t.vendor.newspaperDeliveryForPublisherOrDistributor
    then t.vendor.exchange.retailPriceCents
  else if sale then t.grossReceipts6012 else t.purchasePrice6011

def Billed (sale : Bool) (t : Invoice) (n : Nat) :=
  let atConsumerPrice := Delivery t.vendor.exchange ∨ t.vendor.newspaperDeliveryForPublisherOrDistributor
  (atConsumerPrice ∧ n = t.vendor.exchange.retailPriceCents) ∨
    (¬atConsumerPrice ∧ ((¬sale ∧ n = t.purchasePrice6011) ∨ (sale ∧ n = t.grossReceipts6012)))

theorem measure_by_capacity (sale : Bool) (t : Invoice) (n : Nat) :
    actualMeasure sale t = n ↔ Billed sale t n := by
  simp [Billed,actualMeasure,←charge_deliverer]
  grind

end TaxLaw.CheckCorporate

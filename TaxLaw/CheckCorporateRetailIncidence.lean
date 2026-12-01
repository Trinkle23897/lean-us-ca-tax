import TaxLaw.CheckCorporateRetailActors

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

/-- The invoice is one sale or purchase of tangible property. The
    consumption date can differ from its purchase date. -/
inductive UseCapacity where
  | purchaserOwnAccount | lesseeUnderLease
  deriving Repr, ToJson, FromJson, DecidableEq

structure Invoice where
  vendor : Vendor
  mostRetailSalesInRelevantTwelveMonthsIncludingFiduciarySales : Nat
  additionalRetailerDesignationBySection : Option String
  firstTaxableActOfConsumption : Date
  purchasedForCalifornia : Bool
  otherConsumptionHere : Bool
  assessedUseBy : UseCapacity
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
  OrdinarySeller v ∨ carrierDelivery v ∨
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
  let u := { x.activity with
    purchasedFromRetailer := ascertainRetailer t
    ownerActsOnRightHere := x.activity.ownerActsOnRightHere && t.assessedUseBy == .purchaserOwnAccount
    lesseeHasPossessionOrExercisesRightHere :=
      x.activity.lesseeHasPossessionOrExercisesRightHere && t.assessedUseBy == .lesseeUnderLease }
  {x with activity := u}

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
    !(purchaseRecord t).activity.lesseeHasPossessionOrExercisesRightHere

def AlreadyInSales (t : Invoice) :=
  ¬(t.assessedUseBy = .lesseeUnderLease ∧ t.vendor.exchange.activity.lesseeHasPossessionOrExercisesRightHere) ∧
    t.purchaserEstablishedInclusionInSalesTaxMeasureToBoard

theorem commercial_lease_exception (t : Invoice) : sameMeasure t ↔ AlreadyInSales t := by
  simp [sameMeasure,AlreadyInSales,purchaseRecord,and_comm]
  grind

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
  ⟨bookseller,1400,none,bookstore.day,true,false,.purchaserOwnAccount,true,3200,3200⟩

theorem possession_on_different_accounts :
    let sale := { bookstoreInvoice with vendor.exchange.activity.lesseeHasPossessionOrExercisesRightHere := true }
    useRelief sale = .special true ∧
      useRelief {sale with assessedUseBy := .lesseeUnderLease} = .ordinary false := by decide +kernel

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

/-- The §6012 and §6011 amounts include the retail price required by
    §§6007(a)(2), 6015(c), as well as any other charges in the measure. -/
def actualMeasure (sale : Bool) (t : Invoice) :=
  if sale then t.grossReceipts6012 else t.purchasePrice6011

def Billed (sale : Bool) (t : Invoice) (n : Nat) :=
  (¬sale ∧ n = t.purchasePrice6011) ∨ (sale ∧ n = t.grossReceipts6012)

theorem measure_by_capacity (sale : Bool) (t : Invoice) (n : Nat) :
    actualMeasure sale t = n ↔ Billed sale t n := by
  cases sale <;> simp [Billed,actualMeasure,eq_comm]

end TaxLaw.CheckCorporate

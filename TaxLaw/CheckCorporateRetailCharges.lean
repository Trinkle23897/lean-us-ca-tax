import TaxLaw.CheckCorporateRetailIncidence
import TaxLaw.DieselAtRetail

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean
open RetailTransactionsLaw (DieselPurpose)

structure FuelUse where
  purpose : DieselPurpose
  agriculturalUseEvidenceUnder1533point2 : Bool
  exciseAndCertificate : SalesAct.DieselUse
  deriving Repr, ToJson, FromJson

def farmPurchase (u : FuelUse) :=
  u.agriculturalUseEvidenceUnder1533point2 && RetailTransactionsLaw.qualifies u.purpose

def QualifiedUse (u : FuelUse) :=
  u.purpose ∈ [DieselPurpose.farm263A, .deliverFarmProduct, .qualifyingFoodProcessing] ∧
    u.agriculturalUseEvidenceUnder1533point2

theorem farm_delivery_not_processed_food (u : FuelUse) :
    farmPurchase u ↔ QualifiedUse u := by
  cases h : u.purpose <;> simp [farmPurchase,QualifiedUse,RetailTransactionsLaw.qualifies,h]

def FuelCertificate (f : SalesAct.DieselUse) :=
  f.suppliedCompleteCertificate ∧
   (f.payment60502_2 ∨ (f.exemptPart31 ∧ ¬f.backup60058 ∧ ¬f.payment60108))

theorem certificate_conditions (f : SalesAct.DieselUse) :
    SalesAct.exemptDiesel f ↔ FuelCertificate f := by
  simp [SalesAct.exemptDiesel,FuelCertificate]
  grind

/-- Enter only exclusions from *other*, specifically identified provisions
    for the selected levy. Divide a mixed invoice into uniform rate items. -/
structure OtherReduction where
  authorities : List String
  excludedFromMeasureCents : Nat
  additionalRateReductionPPM : Nat
  deriving Repr, ToJson, FromJson

structure RetailAct where
  entry : Invoice
  fuel60022 : Option FuelUse
  underOtherProvisions : OtherReduction
  deriving Repr, ToJson, FromJson

def Layer.ppm : Layer → Nat
  | .base => 47500
  | .realignment => 5000
  | .reserve => 2500
  | .additionalDiesel => 17500 + 40000

def Layer.statutory (k : Layer) (n : Nat) : Prop :=
  match k with
  | .base => n * 400 = 19 * 1000000
  | .realignment => n * 200 = 1000000
  | .reserve => n * 400 = 1000000
  | .additionalDiesel => n * 400 = (7 + 16) * 1000000

theorem component_rate (k : Layer) (n : Nat) :
    k.ppm = n ↔ k.statutory n := by cases k <;> simp [Layer.ppm,Layer.statutory] <;> omega

def subject (sale : Bool) (k : Layer) (t : RetailAct) :=
  (k != .additionalDiesel || t.fuel60022.isSome) &&
    (if sale then localRetail t.entry else localUse k t.entry)

def Incidence (sale : Bool) (k : Layer) (t : RetailAct) :=
  (k = .additionalDiesel → ∃ f, t.fuel60022 = some f) ∧
    ((sale ∧ RetailHere t.entry) ∨ (¬sale ∧ WithinUse t.entry k))

theorem taxable_transaction (sale : Bool) (k : Layer) (t : RetailAct) :
    subject sale k t ↔ Incidence sale k t := by
  have h := in_state_and_in_time t.entry k
  cases sale <;> simp [subject,Incidence,h.1,h.2,Option.isSome_iff_exists] <;> grind

def removeLevy (sale : Bool) (k : Layer) (t : RetailAct) :=
  (!sale && sameMeasure t.entry) ||
    (k != .realignment && t.fuel60022.any farmPurchase) ||
    (k == .additionalDiesel && t.fuel60022.any (fun f => SalesAct.exemptDiesel f.exciseAndCertificate))

def Free (sale : Bool) (k : Layer) (t : RetailAct) :=
  (AlreadyInSales t.entry ∧ ¬sale) ∨
    ∃ f, t.fuel60022 = some f ∧
      ((QualifiedUse f ∧ k ≠ .realignment) ∨
       (FuelCertificate f.exciseAndCertificate ∧ k = .additionalDiesel))

theorem remove_only_exempt_components (sale : Bool) (k : Layer) (t : RetailAct) :
    removeLevy sale k t ↔ Free sale k t := by
  cases h : t.fuel60022 <;>
    simp [removeLevy,Free,h,commercial_lease_exception,farm_delivery_not_processed_food,certificate_conditions] <;> grind

def reducedByOther (p : OtherReduction) :=
  p.excludedFromMeasureCents != 0 || p.additionalRateReductionPPM != 0

def lawfulMeasure (sale : Bool) (k : Layer) (t : RetailAct) :=
  let p := t.underOtherProvisions
  (!reducedByOther p || (!p.authorities.isEmpty && p.authorities.all (fun id => !id.trimAscii.isEmpty))) &&
    p.excludedFromMeasureCents ≤ actualMeasure sale t.entry && p.additionalRateReductionPPM ≤ k.ppm

structure ComponentTax where
  retailerSalesTax : Bool
  grossMeasureCents : Nat
  statutoryPPM : Nat
  dueMillionthsOfCent : Nat
  deriving Repr, DecidableEq, ToJson

def charged (sale : Bool) (k : Layer) (t : RetailAct) : ComponentTax :=
  let n := actualMeasure sale t.entry
  let base := n - t.underOtherProvisions.excludedFromMeasureCents
  let rate := k.ppm - t.underOtherProvisions.additionalRateReductionPPM
  ⟨sale,n,k.ppm,if removeLevy sale k t then 0 else base * rate⟩

def TaxMeasured (sale : Bool) (k : Layer) (t : RetailAct) (v : ComponentTax) :=
  v.retailerSalesTax = sale ∧ Billed sale t.entry v.grossMeasureCents ∧ k.statutory v.statutoryPPM ∧
    ((Free sale k t ∧ v.dueMillionthsOfCent = 0) ∨
     (¬Free sale k t ∧ v.dueMillionthsOfCent =
        (v.statutoryPPM - t.underOtherProvisions.additionalRateReductionPPM) *
        (v.grossMeasureCents - t.underOtherProvisions.excludedFromMeasureCents)))

theorem tax_product (s : Bool) (k : Layer) (t : RetailAct) (v : ComponentTax) :
    charged s k t = v ↔ TaxMeasured s k t v := by
  cases v
  simp [charged,TaxMeasured,←measure_by_capacity,←component_rate,←remove_only_exempt_components]
  split <;> simp_all [Nat.mul_comm] <;> grind

def measureGap := "Cited nonoverlapping exemptions for this component, within the amount and rate before relief"

def chargeLayer (s : Bool) (k : Layer) (t : RetailAct) : Outcome ComponentTax :=
  requireFacts (clearDates s t.entry) invoiceGap <|
  requireFacts (!subject s k t || lawfulMeasure s k t) measureGap <|
    assess (subject s k t) (removeLevy s k t || reducedByOther t.underOtherProvisions) (charged s k t)

def LayerLaw (s : Bool) (k : Layer) (t : RetailAct) (y : Outcome ComponentTax) :=
  Supported (clearDates s t.entry) invoiceGap
    (Supported (Incidence s k t → lawfulMeasure s k t) measureGap
      (Determination (Incidence s k t)
         (Free s k t ∨ 0 < t.underOtherProvisions.excludedFromMeasureCents ∨
           0 < t.underOtherProvisions.additionalRateReductionPPM)
         (TaxMeasured s k t) y) y) y

theorem privilege_or_consumption (s : Bool) (k : Layer) (t : RetailAct) (y : Outcome ComponentTax) :
    chargeLayer s k t = y ↔ LayerLaw s k t y := by
  apply supported Iff.rfl
  apply supported
  · simp [←taxable_transaction]
    grind
  apply determines (taxable_transaction s k t) _ (tax_product s k t)
  simp [reducedByOther,remove_only_exempt_components,Nat.pos_iff_ne_zero]

def bookCharge : RetailAct := ⟨bookstoreInvoice,none,⟨[],0,0⟩⟩
def bookUsed : RetailAct :=
  {bookCharge with entry := {bookstoreInvoice with purchaserEstablishedInclusionInSalesTaxMeasureToBoard := false}}

def priced (sale : Bool) (k : Layer) :=
  rule (LayerLaw sale k) (chargeLayer sale k) (privilege_or_consumption sale k)
    (if sale then bookCharge else bookUsed)

def baseSale := priced true .base
def baseUse := priced false .base
def reserveSale := priced true .reserve
def reserveUse := priced false .reserve

theorem book_charged_once :
    chargeLayer true .base bookCharge = .ordinary ⟨true,3200,47500,152000000⟩ ∧
    chargeLayer false .base bookCharge = .special ⟨false,3200,47500,0⟩ ∧
    chargeLayer false .reserve bookUsed = .ordinary ⟨false,3200,2500,8000000⟩ := by
  decide +kernel

theorem mandatory_charges_in_drop_shipment :
    let order := { bookUsed with
      entry.vendor.exchange.deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery := true
      entry.vendor.exchange.sellingRetailerNotDoingBusinessHere := true
      entry.vendor.exchange.retailPriceCents := 8000
      entry.grossReceipts6012 := 10000
      entry.purchasePrice6011 := 10000 }
    transferorLiable order.entry.vendor.exchange ∧
    chargeLayer true .base order = .ordinary ⟨true,10000,47500,475000000⟩ ∧
    chargeLayer false .reserve order = .ordinary ⟨false,10000,2500,25000000⟩ := by decide +kernel

end TaxLaw.CheckCorporate

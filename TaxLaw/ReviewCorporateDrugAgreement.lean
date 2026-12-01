import TaxLaw.ReviewEvidence
import TaxLaw.FederalServiceCharges
import TaxLaw.ManufacturerSaleRelief

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open CompanyGroupLaw (dayIndex)
open BusinessCreditsLaw (DrugInvoice agreementStart priceStart negotiationBill)

/-- "Pending" is an affirmative history through the date of sale. -/
inductive NegotiationEvent where
  | unknown | pending | occurred (day : Date)
  deriving Repr, ToJson, FromJson, DecidableEq

def NegotiationEvent.beforeSale (sale : Date) : NegotiationEvent → Option Bool
  | .unknown => none
  | .pending => some false
  | .occurred d => if d.valid then some (d.stamp < sale.stamp) else none

def earlierNegotiation : NegotiationEvent → NegotiationEvent → NegotiationEvent
  | .unknown, _ | _, .unknown => .unknown
  | .pending, other | other, .pending => other
  | .occurred a, .occurred b => .occurred (if a.stamp ≤ b.stamp then a else b)

-- "Ending on" includes the earlier end date. Either known end suffices
-- to exclude a later day even if the other event has not been documented.
def duringNegotiation (start sale : Date) (agreement determination : NegotiationEvent) : Option Bool :=
  let ended := [agreement.beforeSale sale, determination.beforeSale sale]
  if sale.stamp < start.stamp || ended.contains (some true) then some false
  else if ended.contains none then none else some true

inductive DrugDestination where
  | domestic | possession | foreign
  deriving Repr, ToJson, FromJson, DecidableEq

structure DrugHistory where
  invoice : DrugInvoice
  effectiveSale : Date
  agreement1193 : NegotiationEvent
  priceAgreed : NegotiationEvent
  determination1192 : NegotiationEvent
  destination : DrugDestination
  makerSaleForExportOrSecondPurchaserExport : Bool
  actualSaleBeforeRetiming : Option Date
  shipment : Option Date
  exportProof : Option Date
  deriving Repr, ToJson, FromJson

def drugExport (x : DrugHistory) : Option Bool := do
  if x.destination != .foreign || !x.makerSaleForExportOrSecondPurchaserExport then return false
  let proof ← x.exportProof
  let sale := x.actualSaleBeforeRetiming.getD x.effectiveSale
  guard (sale.valid && proof.valid && x.shipment.all Date.valid &&
    (!x.invoice.timingAdjusted || x.actualSaleBeforeRetiming.isSome))
  return BusinessCreditsLaw.evidenceWithin {BusinessCreditsLaw.exportedSupply.supply with
    sale := sale, earlierShipment := x.shipment, qualifyingEvidence := some proof}

def agreementPeriod (x : DrugHistory) (price : Bool) :=
  duringNegotiation (if price then priceStart x.invoice else agreementStart x.invoice)
    x.effectiveSale (if price then x.priceAgreed else x.agreement1193) x.determination1192

def drugDatesValid (x : DrugHistory) :=
  let consistent :=
    match x.agreement1193, x.priceAgreed with
    | .occurred a, .occurred p => decide (a.stamp ≤ p.stamp)
    | .pending, .occurred p => decide (x.effectiveSale.stamp < p.stamp)
    | _, _ => true
  consistent && x.effectiveSale.valid && x.invoice.drugListedOn.valid && x.invoice.initialYear ≥ 2026 &&
    [x.agreement1193,x.priceAgreed,x.determination1192].all (fun e =>
      match e with | .occurred d => d.valid && x.invoice.drugListedOn.stamp ≤ d.stamp | _ => true)

-- Earlier is the original ledger aggregated as one PriceDay per drug per
-- earlier calendar day with activity. Recompute both current-day deadlines and
-- the possession/export rule from the supplementary facts.
def negotiationRate (x : DrugHistory) : Option Nat := do
  guard (drugDatesValid x)
  let q := x.invoice.sale
  if !q.manufacturerProducerOrImporterSale || !q.negotiationEligibleListed ||
      !q.madeOrEnteredInStatutoryUS || x.effectiveSale.stamp < x.invoice.drugListedOn.stamp ||
      q.today.terminationSuspension then return 0
  let statuses := [agreementPeriod x false,agreementPeriod x true]
  if drugExport x == some true then return 0
  if q.today.renegotiationPeriod || q.today.certifiedInformationPeriod || statuses.contains (some true) then
    guard ((drugExport x).isSome)
    return CompanyGroupLaw.effectiveRate q
  guard (!statuses.contains none)
  return 0

def pricePeriodEvidence (price : Bool) (x : DrugHistory) : List (Norm Effect) :=
  let start := if price then priceStart x.invoice else agreementStart x.invoice
  let valid := drugDatesValid x
  let stop := earlierNegotiation (if price then x.priceAgreed else x.agreement1193) x.determination1192
  let active := agreementPeriod x price
  let rate := negotiationRate x
  [clause (!valid) False (.missing "Valid publication, effective sale and agency dates."),
   clause valid False (.date start),
   clause valid False (match stop with
     | .unknown => .missing "First agreement or HHS determination date, or confirmed absence through sale."
     | .pending => .finding "No terminating event as of sale" true
     | .occurred d => .date d),
   clause (valid && active.isSome) False (.finding "Sale date in the specified period" (active == some true)),
   clause (valid && rate.isNone) False (.missing "Agreement dates or export evidence."),
   clause rate.isSome False (.units "percent of tax plus applicable sales price" (rate.getD 0))]

def drugTerritories (x : DrugHistory) : List (Norm Effect) :=
  let q := x.invoice.sale
  let rate := negotiationRate x
  [clause True False (.reference "US:4132/c/2"),
   clause True False (.reference "US:4132/c/4"),
   clause (x.destination == .possession) False (.barred "Section 4221(a)(2) export treatment."),
   clause (drugExport x == some true) False (.right "Export treatment under sections 5000D(g) and 4662(e)(1)."),
   clause (!q.manufacturerProducerOrImporterSale) False (.finding "Taxable sale by specified seller" false),
   clause rate.isNone False (.missing "Effective statutory period, actual sale or export proof dates."),
   clause rate.isSome False (.units "percent of tax plus applicable sales price" (rate.getD 0)),
   clause True False (.barred "Covering over section 5000D revenue under section 7652(a)(3) or (b)(3).")]

def negotiationExample : DrugHistory :=
  ⟨negotiationBill,⟨2025,3,2⟩,.occurred ⟨2025,3,4⟩,.pending,.occurred ⟨2025,3,12⟩,
     .possession,false,none,none,none⟩

def negotiationDeadline (price : Bool) : Rule := rule (pricePeriodEvidence price) negotiationExample
def possessionNegotiation : Rule := rule drugTerritories negotiationExample

theorem earlier_determination_ends_both (x : DrugHistory) (price : Bool)
    (h : x.determination1192.beforeSale x.effectiveSale = some true) :
    agreementPeriod x price = some false := by
  simp [agreementPeriod, duringNegotiation, h]

theorem agreement_and_determination_stop_separately :
    let d := negotiationExample
    agreementPeriod {d with effectiveSale := ⟨2025,3,4⟩} false = some true ∧
    agreementPeriod {d with effectiveSale := ⟨2025,3,5⟩} false = some false ∧
    agreementPeriod {d with effectiveSale := ⟨2025,3,5⟩} true = some true ∧
    negotiationRate {d with effectiveSale := ⟨2025,3,13⟩, priceAgreed := .unknown} = some 0 ∧
    negotiationRate {d with determination1192 := .unknown} = none ∧
    negotiationRate {d with effectiveSale := ⟨2025,3,5⟩, priceAgreed := .occurred ⟨2025,3,4⟩} = some 0 :=
  by decide +kernel

theorem territory_and_export :
    let x := {negotiationExample with makerSaleForExportOrSecondPurchaserExport := true, exportProof := some ⟨2025,9,1⟩}
    negotiationRate x = some 65 ∧ negotiationRate {x with destination := .foreign} = some 0 ∧
    negotiationRate {x with destination := .foreign, exportProof := some ⟨2025,9,2⟩} = some 65 ∧
    negotiationRate {x with invoice := {x.invoice with sale := {x.invoice.sale with manufacturerProducerOrImporterSale := false}}} = some 0 :=
  by decide +kernel

/-- A uniformly priced lot. Price is the total for all units after adjustments.
    'separateTax' indicates a tax-exclusive charge. The other case presumes
    the invoice amount already includes the charge. -/
structure MedicareLot where
  history : DrugHistory
  units : Nat
  eligibleUnits : Option Nat
  separateTax : Bool
  filedOn : Date
  useSafeHarbor : Bool
  firstSafeQuarter : Option Date
  allDesignatedSalesIncluded : Bool
  methodAlreadyReported : Option Bool
  supersedingUpdateEffective : Option Date
  deriving Repr, ToJson, FromJson

def quartersThrough (d : Date) := d.year*4+d.quarter

def allocationLocked (x : MedicareLot) :=
  x.firstSafeQuarter.any fun start =>
    let s := quartersThrough x.history.effectiveSale
    let updated := x.supersedingUpdateEffective.any (fun d => d.stamp ≤ x.history.effectiveSale.stamp)
    !updated && quartersThrough start ≤ s && s < quartersThrough start+4

def barredAllocationChange (x : MedicareLot) :=
  x.methodAlreadyReported.any (· != x.useSafeHarbor) ||
    (!x.useSafeHarbor && allocationLocked x) || (x.useSafeHarbor && !x.allDesignatedSalesIncluded)

def allocableMedicare (x : MedicareLot) : Option (Nat × Nat) := do
  guard (x.units > 0 && !barredAllocationChange x && x.filedOn.valid &&
    x.history.effectiveSale.valid && x.history.effectiveSale.stamp ≤ x.filedOn.stamp &&
    !(x.firstSafeQuarter.any fun d => !d.valid || quartersThrough x.history.effectiveSale < quartersThrough d) &&
    !(x.supersedingUpdateEffective.any fun d => !d.valid))
  if x.useSafeHarbor then
    guard (x.filedOn.stamp ≥ 20241231 &&
      !(x.supersedingUpdateEffective.any fun d => d.stamp ≤ x.filedOn.stamp))
    return (40,100)
  let eligible ← x.eligibleUnits
  guard (eligible ≤ x.units)
  return (eligible,x.units)

def allocatedDrugTax (x : MedicareLot) : Option (Nat × Nat) := do
  let p ← negotiationRate x.history
  if p == 0 then return (0,1)
  let (covered,total) ← allocableMedicare x
  return (x.history.invoice.sale.netPrice*p*covered, (if x.separateTax then 100-p else 100)*total)

def drugTaxGuidance (x : MedicareLot) : List (Norm Effect) :=
  let rate := negotiationRate x.history
  let active := rate.any (· > 0)
  let fraction := allocableMedicare x
  let allocated := allocatedDrugTax x
  [clause True False (.duty "Treasury issues necessary section 5000D guidance."),
   clause (active && x.useSafeHarbor) False (.duty "Apply Rev. Proc. 2025-9 uniformly for four consecutive quarters, subject to a rate update."),
   clause (active && barredAllocationChange x) False (.barred "Nonuniform allocation or forbidden method change."),
   clause (active && fraction.isSome) False (.units "cumulative day" (dayIndex x.history.invoice.sale)),
   clause (active && fraction.isSome) False (.ratio (fraction.getD (0,1)).1 (fraction.getD (0,1)).2),
   clause allocated.isNone (active && barredAllocationChange x)
     (.missing "Applicable period, eligible units, filing and quarter dates, or superseding allocation guidance."),
   clause allocated.isSome False (.ratio (allocated.getD (0,1)).1 (allocated.getD (0,1)).2),
   clause (allocated.any (fun q => q.1 > 0)) False (.duty "Report and pay section 5000D tax with quarterly Form 720.")]

def drugLotExample : MedicareLot := ⟨negotiationExample,10,none,true,⟨2025,4,30⟩,true,none,true,none,none⟩
def medicareSales : Rule := rule drugTaxGuidance drugLotExample

theorem lot_share_and_method_lock :
    let lot := drugLotExample
    allocatedDrugTax lot = some (9100000,3500) ∧
    allocatedDrugTax {lot with separateTax := false} = some (9100000,10000) ∧
    allocatedDrugTax {lot with useSafeHarbor := false} = none ∧
    allocatedDrugTax {lot with useSafeHarbor := false, eligibleUnits := some 10} = some (2275000,350) ∧
    allocatedDrugTax {lot with methodAlreadyReported := some false} = none ∧
    allocationLocked {lot with firstSafeQuarter := some ⟨2024,4,1⟩} = true ∧
    allocationLocked {lot with firstSafeQuarter := some ⟨2024,1,1⟩} = false :=
  by decide +kernel
end TaxLaw.ReviewCorporate

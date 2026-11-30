import TaxLaw.StateRetailTaxLayers
import TaxLaw.ResaleStockAndFuel

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def fuelExciseLine (q : JointCondition.ManufacturerTax) : GoodsLaw.TaxLine × Nat :=
  (.gasolineProductionOrImportOrOtherManufacturer q.paidSection4081or4091 false
    (RetailTransactionsLaw.requestValid q && JointCondition.mayCertify q && q.facts.gaveCertificate),q.amountPaidCents)
def purchaseFuelCertificateRows (src : String) (q : JointCondition.ManufacturerTax) : Plan RegionalEffect :=
  let p := q.facts
  let ok := RetailTransactionsLaw.requestValid q
  let back := ok && JointCondition.disqualifiedUse q
  let estimate := (RetailTransactionsLaw.taxOnFuelChange q).bind (·.useTax)
  let row := regionalRow
  ⟨src,[row (ok && JointCondition.mayCertify q) "May certify §4081 or §4091 manufacturers' or importers' excise on fuel purchase." ++
      regionalAmount ok (JointCondition.excludedExcise q) ++ seek (!ok) "Check fuel quantities and excise.",
    row (ok && SalesAct.fuelPermit p) "Qualified purchaser.",
    row (ok && 2*p.wasEligible > p.priorPurchases) "Majority entitled to federal credit or refund last calendar year.",
    row (ok && p.similarBusiness && 2*p.expectedEligible > p.expectedPurchases) "Business substantially unchanged. Majority expected to qualify.",
    row p.permit "Valid California seller permit.",
    row back "Use tax due on affected federal excise." ++ regionalAmount back p.affectedExcise ++
      regionalAmount (back && estimate.isSome) ((estimate.map (·.netCents)).getD 0) ++
      seek (back && estimate.isNone) "Verify applicable local rate and date of disqualifying use.",
    row back "Report and pay for period of disqualifying use." ++ startsOn (back && q.useDate.valid) q.useDate]⟩
def fuelPurchaseProof : JointCondition.ManufacturerTax :=
  ⟨⟨true,true,51,100,51,100,true,true,500⟩,true,1000,3,.verifiedAllIn 97500,⟨2025,8,1⟩⟩

structure GrossMeasure where
  invoice : GoodsLaw.Invoice
  eligibleLocalUsePortion : Nat
  separateFuelCertificates : List JointCondition.ManufacturerTax
  deriving Repr, ToJson, FromJson
def measureInvoice (p : GrossMeasure) : GoodsLaw.Invoice :=
  {p.invoice with distinctLevies := p.invoice.distinctLevies ++ p.separateFuelCertificates.map fuelExciseLine}
def levyLineTotal (q : GoodsLaw.Invoice) (test : GoodsLaw.TaxLine → Bool) :=
  ((q.distinctLevies.filter (fun x => test x.1)).map Prod.snd).sum
def retailMeasure (sale : Bool) (p : GrossMeasure) : Option Shops.FiguresTax := do
  let x := measureInvoice p
  guard (p.eligibleLocalUsePortion ≤ levyLineTotal x (· == .caLocal true true) &&
    p.separateFuelCertificates.all RetailTransactionsLaw.requestValid)
  GoodsLaw.basis sale x
def grossMeasureRows (src : String) (p : GrossMeasure) : Plan RegionalEffect :=
  let sale := src == "6012"
  let x := measureInvoice p
  let result := retailMeasure sale p
  let amount := result.getD ⟨0,0,0,0,0,0,false⟩
  let price := x.ordinary
  let ok := result.isSome
  let line := levyLineTotal x
  let manufacturer := fun (exempt : Bool) => line (fun t => match t with
    | .gasolineProductionOrImportOrOtherManufacturer .. => Shops.excludedLevy (GoodsLaw.convertLine t) == exempt
    | _ => false)
  let rights := x.royaltiesAndPhysicalPart.filter (·.agreementHolderAssignsOrLicensesPatentOrCopyrightToMakeSellProductOrUseProcess)
  let stated := rights.any (fun r => r.reasonableSeparatePhysical.isSome)
  let offered := rights.any (fun r => r.comparablePriorThirdPartySeparate.isSome)
  let tta := fun (test : Bool) (how : String) =>
    let applies := ok && rights.isSome && test
    regionalRow applies how ++ regionalAmount applies amount.valueFromTransferCents ++
      regionalAmount applies ((rights.map (·.fullAmountIncludingIntangible)).getD 0 - amount.valueFromTransferCents)
  let row := regionalRow ok
  let showAmount := regionalAmount ok
  let cost := amount.salesPriceCents - amount.receiptsCents
  let gas := showAmount (line (· == .caGasolinePart2) + manufacturer false)
  let initial := [
    showAmount (if sale then amount.receiptsCents else amount.salesPriceCents) ++
      seek (!ok) "Reconcile integral or overlapping charges, refund, handling, physical/IP values and certificates.",
    row "No ordinary property cost deduction." ++ regionalRow (ok && amount.vendorRefundBarred)
      "Elected deduction on resale before use. Vendor credit or refund barred." ++ regionalAmount (ok && sale) cost,
    row "No deduction for costs, materials, labor, service, interest, loss or other seller expenses.",
    row "Transportation cost subject only to enumerated exclusions."]
  let includeLines := [row "Include in total consideration.",showAmount price.servicesPartOfSale]
  let credit := showAmount price.nonCashAndCredits
  let additions := if sale then [gas] ++ includeLines ++ [row "Include all cash, credits and property.",credit]
    else includeLines ++ [credit,gas]
  let exclusions := [
    row "Excluded amounts follow. Technology rows show taxable tangible and excluded intangible portions.",
    showAmount price.cashDiscountTaken,showAmount amount.returnsCents,showAmount price.installation,
    showAmount (line (· == .usRetailNonmanufacturer)),showAmount (manufacturer true),
    showAmount (line (· == .caLocal true true) - p.eligibleLocalUsePortion),showAmount p.eligibleLocalUsePortion,
    showAmount (Retail.freightExclusion price),showAmount (if GoodsLaw.omitted x.landfill then x.landfill.amount else 0),
    showAmount (line (· == .motorCoachOrHomeTaxOrFee true true)),
    tta stated "Reasonable stated physical price.",
    tta (!stated && offered) "Comparable third-party sale, lease or offer.",
    tta (!stated && !offered) "Twice material and labor cost.",
    regionalRow (ok && rights.isSome) "Patent or copyright holder grants rights to make and sell product or use process.",
    showAmount (line (· == .caDieselPart31)),showAmount (line (· == .caTribe true true)),
    row "Tribal exclusion limited to substantially compliant retailers."]
  let taxAdded := if sale then [showAmount (GoodsLaw.salesReimbursement true x) ++
    row "Remove only sales tax proved added and unabsorbed under Civil Code §1656.1."] else []
  ⟨src,initial ++ additions ++ exclusions ++ taxAdded⟩
def measureExample : GrossMeasure :=
  let q := (GoodsLaw.saleBeforeUse false).invoice
  ⟨{q with royaltiesAndPhysicalPart := some ⟨true,none,none,7000,500,26000⟩},0,[fuelPurchaseProof]⟩
theorem mixed_invoice_uses_fuel_certificate :
    let less := {fuelPurchaseProof with facts := {fuelPurchaseProof.facts with wasEligible := 50}}
    ((RetailTransactionsLaw.taxOnFuelChange fuelPurchaseProof).bind (·.useTax)).map (·.netCents) = some 49 ∧
    ((retailMeasure true measureExample).map (·.receiptsCents)) = some 45000 ∧
    ((retailMeasure false measureExample).map (·.salesPriceCents)) = some 105000 ∧
    ((retailMeasure true {measureExample with separateFuelCertificates := [less]}).map (·.receiptsCents)) =
      some 46000 := by decide +kernel
end TaxLaw.StateProcedureLaw

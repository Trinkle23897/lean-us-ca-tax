import TaxLaw.BulkPrepay
namespace TaxLaw.Merchants
open Lean SourceReading
inductive RefundSource where
  | exportedForSale | soldExempt6352_6357_6381Or6396 | enumeratedLossBeforeRetail
  | approvedTerminalSameSupplierAmountProvedDuplicated (duplicate : Nat)
  | worthlessChargedOffForIncomeOrNonfilerGAAP (totalIncludingPrepay alreadyPaid laterCollected : Nat)
  | other
def portion (prepaid payment gross : Nat) :=
  if gross = 0 then 0 else (prepaid*(min payment gross) + gross/2)/gross
def fuelRefund (paid : Nat) : RefundSource → Nat × Nat
  | .other => (0,0)
  | .approvedTerminalSameSupplierAmountProvedDuplicated n => (min paid n,0)
  | .worthlessChargedOffForIncomeOrNonfilerGAAP total was new =>
    let reimbursed := portion paid was total
    (if total = 0 then 0 else paid-reimbursed,portion paid (was+new) total - reimbursed)
  | _ => (paid,0)
def refundFuel : Article "CA:6480.6" :=
  ⟨onFacts (fun q : Nat × RefundSource => (fuelRefund q.1 q.2,
    "Refund or authorized credit. Include corresponding recovered gallons and pay with first later return."))⟩
structure DieselSale where
  toCustomer : SalesAct.Fuel
  supplierSoldOn : Date
  milliGallons : Nat
  farmCertificate : Option FarmCertificate
  bothSalesSamePeriodAllUnitsRetailSingleUseSupplierChargePaid : Bool
  keepsInvoiceAndPaymentProof : Bool
  supplierNoncompliant : Bool
  deriving ToJson, FromJson, Repr
structure FuelBalance where
  rateMillsPerGallon : Nat
  chargedEarlierCents : Nat
  salesTaxCents : Nat
  creditCents : Nat
  afterCreditCents : Int
  deriving ToJson, Repr, DecidableEq
def fuelBalance (x : DieselSale) (finalSalesCents : Nat) : FuelBalance :=
  let d : FuelSale := ⟨x.supplierSoldOn,⟨.diesel,true,false,false,false,true,true⟩,x.milliGallons,false,false,x.farmCertificate⟩
  let n := prepaid d
  let credit := if x.keepsInvoiceAndPaymentProof then n else 0
  ⟨published .diesel x.supplierSoldOn/10,n,finalSalesCents,credit,(finalSalesCents : Int)-(credit : Int)⟩
def retailOffset (x : DieselSale) : Except String FuelBalance := do
  if !x.supplierSoldOn.valid2025 || x.supplierSoldOn.stamp > x.toCustomer.date.stamp ||
    !x.bothSalesSamePeriodAllUnitsRetailSingleUseSupplierChargePaid || x.toCustomer.use.laterTaxable60050 ||
    farmFree x.farmCertificate > x.milliGallons then
    throw "Verify one period, required and paid prepayment, qualifying volume and dates"
  let bill ← SalesAct.fuel x.toCustomer
  return fuelBalance x bill.dueOnSaleCents
def viaSupplier (day : Date) (failed : Bool) : DieselSale :=
  ⟨{SalesAct.pump false false false with date := day, fullTaxablePriceCents := 500000},
   day,1000000,none,true,true,failed⟩
def truck (afterJuly failed : Bool) :=
  viaSupplier (if afterJuly then ⟨2025,7,1⟩ else ⟨2025,6,30⟩) failed
def farmer (over : Bool) : DieselSale :=
  let q := truck true false
  {q with toCustomer := {q.toCustomer with farmOrProcessingQualifiedWithEvidence := true}
          farmCertificate := some ⟨250000+(if over then 100 else 0),1000000,true,true,1000000⟩}
theorem no_loss_for_supplier (x : DieselSale) (tax : Nat) :
    fuelBalance {x with supplierNoncompliant := true} tax = fuelBalance x tax ∧
    (fuelBalance x tax).afterCreditCents + (fuelBalance x tax).creditCents = (tax : Int) := by
  constructor
  · rfl
  · simp only [fuelBalance]; omega
end TaxLaw.Merchants

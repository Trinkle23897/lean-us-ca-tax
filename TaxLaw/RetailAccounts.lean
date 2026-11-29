import TaxLaw.ProgramLocation
namespace TaxLaw.Shops
open Lean SourceReading

inductive LevyKind where
  | usRetailOrUse | manufacturerExcise (fuel4081Or4091 refundOr6245_5Certificate : Bool)
  | caPart2 | local (qualifyingStatedPercent : Bool) | tribe (percentRetail substantiallyCompliant : Bool)
  | vehicleHomeCoach (paidCAAddedOrPercentage : Bool) | caDiesel31 | other
  deriving Repr, ToJson, FromJson
def excludedLevy : LevyKind → Bool
  | .usRetailOrUse | .caDiesel31 => true
  | .manufacturerExcise fuel cert => fuel && cert
  | .local valid | .vehicleHomeCoach valid => valid
  | .tribe levy good => levy && good
  | .caPart2 | .other => false
structure Royalties where
  agreementHolderAssignsOrLicensesPatentOrCopyrightToMakeSellProductOrUseProcess : Bool
  reasonableSeparatePhysical : Option Nat
  comparablePriorThirdPartySeparate : Option Nat
  materials : Nat
  labor : Nat
  fullAmountIncludingIntangible : Nat
  deriving Repr, ToJson, FromJson
def valued (q : Royalties) :=
  if !q.agreementHolderAssignsOrLicensesPatentOrCopyrightToMakeSellProductOrUseProcess
  then q.fullAmountIncludingIntangible
  else (q.reasonableSeparatePhysical <|> q.comparablePriorThirdPartySeparate).getD (2*(q.materials+q.labor))
theorem separate_first (q : Royalties) (v : Nat)
    (ok : q.agreementHolderAssignsOrLicensesPatentOrCopyrightToMakeSellProductOrUseProcess)
    (given : q.reasonableSeparatePhysical = some v) : valued q = v := by simp [valued,ok,given]

structure Returned where
  propertyPrice : Nat
  cashOrCredit : Nat
  validRestockOrHandling : Nat
  mandatoryReplacementPrice : Option Nat
  deriving Repr, ToJson, FromJson
def excludeReturn (p : Returned) :=
  if p.cashOrCredit + p.validRestockOrHandling = p.propertyPrice &&
    !(p.mandatoryReplacementPrice.any (· > p.propertyPrice)) then p.propertyPrice else 0
theorem conditional_refund (p : Returned) (a : Nat) (need : p.mandatoryReplacementPrice = some a)
    (expensive : a > p.propertyPrice) : excludeReturn p = 0 := by simp [excludeReturn,need,expensive]

structure Figures where
  ordinary : Retail.Price
  rights : Option Royalties
  taxes : List (LevyKind × Nat)
  landfillCharge : Nat
  landfillSeparateReasonableOrOnlyTransport : Bool
  salesTaxAddedAndNotAbsorbedProved : Nat
  returned : Option Returned
  costPreviouslyTaxedForNonResale : Nat
  noPriorUseOtherThanStockDemonstrationOrDisplayAndElected : Bool
  amountsDisjointExclusiveSaleAndReturnVerified : Bool
  deriving Repr, ToJson, FromJson
structure FiguresTax where
  valueFromTransferCents : Nat
  includedTaxesCents : Nat
  ordinaryChargeCents : Nat
  returnsCents : Nat
  salesPriceCents : Nat
  receiptsCents : Nat
  vendorRefundBarred : Bool
  deriving DecidableEq, Repr, ToJson
def accounts (x : Figures) : FiguresTax :=
  let t := (x.rights.map valued).getD 0
  let levies := (x.taxes.map fun (kind,n) => if excludedLevy kind then 0 else n).sum
  let charge := Retail.salePrice x.ordinary + if x.landfillSeparateReasonableOrOnlyTransport then 0 else x.landfillCharge
  let refunds := (x.returned.map excludeReturn).getD 0
  let net := t+levies+charge-refunds
  let credit := if x.noPriorUseOtherThanStockDemonstrationOrDisplayAndElected then x.costPreviouslyTaxedForNonResale else 0
  ⟨t,levies,charge,refunds,net,net-credit,decide (credit > 0)⟩
def validAccount (x : Figures) :=
  let a := accounts x
  x.amountsDisjointExclusiveSaleAndReturnVerified &&
  x.ordinary.cashDiscountTaken ≤ Retail.salePrice {x.ordinary with cashDiscountTaken := 0} &&
  !(x.returned.any (fun q => q.propertyPrice > a.ordinaryChargeCents ||
                         q.cashOrCredit+q.validRestockOrHandling > q.propertyPrice)) &&
  (!a.vendorRefundBarred || x.costPreviouslyTaxedForNonResale ≤ a.salesPriceCents) &&
  !(x.rights.any (fun p => valued p > p.fullAmountIncludingIntangible))
def priceBasis : Article "CA:6011" :=
  ⟨direct validAccount (fun q => (accounts q).salesPriceCents)⟩
def grossBasis : Article "CA:6012" :=
  ⟨direct validAccount (fun q => ((accounts q).receiptsCents,(accounts q).vendorRefundBarred))⟩
theorem no_second_credit (x : Figures) (h : (accounts x).vendorRefundBarred = false) :
    (accounts x).salesPriceCents = (accounts x).receiptsCents := by
  simp only [accounts] at *
  grind
end TaxLaw.Shops

import TaxLaw.FiledPurchases
namespace TaxLaw.GoodsLaw
open Lean
def charge (cents : Nat) : Invoice :=
   ⟨{money := cents},none,false,[],⟨0,false,false,0,false⟩,0,false,⟨0,false,false,false,false,false⟩,none,0,true⟩
def priorTax (before : Bool) (n := 5400) : PurchaseTax.OtherPayment :=
    ⟨⟨2025,8,1⟩,before,true,n⟩
-- Volumes and merchandise from the Illustration in Regulation 1684.
-- Household, rate, dates, other-state tax and later orders are synthetic.
def watchOrder (before : Nat) (other : Option PurchaseTax.OtherPayment := none)
   (price := 90000) : Order :=
   let j := Cases.jewelry before
   ⟨j.date,j.location,j.site,charge price,j.seller,price,price,other,0,0,0,0,true⟩
def saleBeforeUse (firstUsed : Bool) : Order :=
   let v := watchOrder 0
   { v with site := .soldAndTakenHere, seller := Cases.localSale.seller,
            invoice := {v.invoice with earlierPurchase := ⟨60000,true,true,false,!firstUsed,true⟩}}
def fromOutside (p : Order) (estimate := false) : Shopper :=
   ⟨(PurchaseTax.shopper [] false).taxpayer,p,estimate,true⟩
def payFirst (p : Bool) := fromOutside (watchOrder 49950000 (some (priorTax p)))
def liability (q : Shopper) : Option (Int × Int × Nat × Int × Nat) :=
   (incomeAndUse q).toOption.map fun r =>
    (r.form.income.federal.line.netTax, r.form.income.california.netTax,
     r.form.reported,r.form.netTaxPlusReportedUse,r.form.settlement.incomeDue)
set_option maxRecDepth 100000
theorem same_day_priority :
   liability (payFirst true) = some (13455,5056,34,18545,34) ∧
   liability (payFirst false) = some (13455,5056,88,18599,88) ∧
   liability {payFirst true with electTable := true} = some (13455,5056,11,18522,11) := by
   constructor
   · decide +kernel
   constructor <;> decide +kernel
theorem collect_next :
   let both := fun x => (post x).toOption.map fun w =>
        (w.sellerAndBuyer.stateEconomicAfter,w.whenUnder6203,
         w.sellerAndBuyer.requiredUseCollection,w.sellerAndBuyer.buyerUseOutstanding)
   both (watchOrder 49950000) = some (true,.noDutyHere,0,8775) ∧
    both (watchOrder 50040000) = some (true,.sale,8775,8775) ∧
    both {watchOrder 50040000 with amountOnConformingReceipt := 8775} = some (true,.sale,8775,0) := by
   decide +kernel
theorem sales_basis_after_use :
   let bill := fun q => (post (saleBeforeUse q)).toOption.map
      fun a => (a.sellerAndBuyer.retailerSalesLiability,a.amounts.vendorRefundBarred,a.amounts.salesPriceCents)
   bill false = some (2925,true,90000) ∧ bill true = some (8775,false,90000) := by decide +kernel
theorem price_to_use_table :
   let read := fun n => (incomeAndUse (fromOutside (watchOrder 0 none n) true)).toOption.map
                          (fun r => (r.form.sheet.fromTable,r.form.reported))
   read 99999 = some (11,11) ∧ read 100000 = some (0,98) ∧
   read 1000000 = some (0,975) ∧ read 1000001 = none := by decide +kernel
end TaxLaw.GoodsLaw

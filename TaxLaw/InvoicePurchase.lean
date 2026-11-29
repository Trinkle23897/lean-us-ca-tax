import TaxLaw.FiscalShare
import TaxLaw.WorksheetCases
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
open Retail (Situs Nexus)
-- One resolved outright taxable purchase through an ordinary retailer.
-- No marketplace, leases, drop shipments, counterfeit goods or special
-- exclusions. Tax and sales volumes need not have the same measure.
structure Order where
    day : Date
    location : California.Sales.Location
    site : Situs
    invoice : Invoice
    seller : Nexus
    caDeliveredCents : Nat
    inOrDeliveredCents : Nat
    paymentElsewhere : Option PurchaseTax.OtherPayment
    caDirectUnrelatedToReceipt : Nat
    amountOnConformingReceipt : Nat
    otherAmountCollectedAsTax : Nat
    amountOfExcessReturned : Nat
    ordinaryTaxableGoodsDatesPlacesContactsVolumesPaymentsAndNoExceptionsEstablished : Bool
    deriving Repr,ToJson,FromJson
def localSale (x : Order) := x.site == .soldAndTakenHere
def confirmed (x : Order) :=
   x.ordinaryTaxableGoodsDatesPlacesContactsVolumesPaymentsAndNoExceptionsEstablished &&
   x.day.valid2025 && x.amountOfExcessReturned ≤ x.otherAmountCollectedAsTax &&
   (if localSale x then x.paymentElsewhere.isNone &&
     (x.caDirectUnrelatedToReceipt+x.amountOnConformingReceipt+x.otherAmountCollectedAsTax == 0)
    else x.paymentElsewhere.all fun t => t.paidOn.valid)
def caPayments (x : Order) (due : Nat) : Demands :=
  ⟨due,x.caDirectUnrelatedToReceipt,Retail.stateNexus x.seller || x.seller.registeredVoluntarily,
      true,x.amountOnConformingReceipt,false,0,false,true⟩
def locationFacts (x : Order) : Collection :=
  ⟨x.day,none,x.seller,!localSale x,false,false,false,false,false⟩
def retailFacts (x : Order) (n : Nat) : DispositionFacts :=
   ⟨x.day,true,false, !Retail.stateNexus x.seller,n,false,false,⟨.other,none,none⟩,
     ⟨.elseWhere,true,true,true,false,false,false⟩⟩
def statutoryBase (x : Order) (b : Shops.FiguresTax) : Transaction :=
   ⟨x.day,localSale x,!localSale x,b.receiptsCents,b.salesPriceCents⟩
def charged (x : Order) (b : Shops.FiguresTax) := amount (localSale x) (statutoryBase x b)
def asPurchase (x : Order) (b : Shops.FiguresTax) : PurchaseTax.Purchase :=
   ⟨1,⟨x.day,x.location,x.site,{money := charged x b},.ordinary,x.seller,none,
      x.caDeliveredCents,x.inOrDeliveredCents,0,x.caDirectUnrelatedToReceipt+provenPaid (caPayments x 0)⟩,
        false,x.paymentElsewhere⟩
def toState (x : Order) (due : Nat) : Proceeds :=
    ⟨due,x.otherAmountCollectedAsTax,x.amountOfExcessReturned⟩
structure Posting where
    amounts : Shops.FiguresTax
    sellerAndBuyer : Retail.Duty
    whenUnder6203 : SalesAct.WhenDue
    retailerUseAndExcessDebt : Nat
    deriving Repr,ToJson
def post (x : Order) : Except String Posting :=
   if !confirmed x then .error "Check date, levy, ordinary taxable transaction, excess refund and contacts."
   else match basis (localSale x) x.invoice,collectAt (locationFacts x) with
   | some b,some w => match Retail.calculate (PurchaseTax.preparedSale (asPurchase x b)) with
      | .error e => .error e
      | .ok r => .ok ⟨b,r,w,VehicleFlow.debt r.requiredUseCollection x.otherAmountCollectedAsTax x.amountOfExcessReturned⟩
   | _,_ => .error "Review receipts, price and operative version before imposing tax."
def Posted (x : Order) (v : Posting) :=
   confirmed x ∧ basis (localSale x) x.invoice = some v.amounts ∧
   collectAt (locationFacts x) = some v.whenUnder6203 ∧
   Retail.calculate (PurchaseTax.preparedSale (asPurchase x v.amounts)) = .ok v.sellerAndBuyer ∧
   fromSeller (toState x v.sellerAndBuyer.requiredUseCollection) = some v.retailerUseAndExcessDebt
theorem same_invoice (x : Order) (v : Posting) (ok : post x = .ok v) : Posted x v := by
   unfold post at ok;split at ok <;> try contradiction
   split at ok <;> try contradiction
   split at ok <;> try contradiction
   cases ok
   simp only [Posted,fromSeller,toState]
   grind [confirmed]
def creditsFor (x : Order) (a : Levy) : MultiState :=
   ⟨x.day,a,x.paymentElsewhere.toList.map (fun p => ⟨p,0⟩),false⟩
theorem matching_payments (x : Order) (b : Shops.FiguresTax) (a : Levy)
      (h : confirmed x) :
   acceptable (creditsFor x a) ∧ pool (creditsFor x a) = PurchaseTax.permittedPayment (asPurchase x b) := by
   cases p : x.paymentElsewhere <;> simp [acceptable,pool,paidCredit,creditsFor,p,asPurchase,
       PurchaseTax.permittedPayment,confirmed] at * <;>grind
end TaxLaw.GoodsLaw

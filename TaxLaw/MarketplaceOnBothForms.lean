import TaxLaw.FacilitatorReliefLimits
import TaxLaw.WorksheetCases
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Retail PurchaseTax

/-- One personal purchase on behalf of a third-party seller, outside
    California with delivery and first use at the given California
    location. Ordinary tangible goods. Use the actual-cost worksheet.
    A discharge means a payment or an authorized, conforming receipt
    on this same item. The purchaser's income-tax ledger is separate. -/
structure Checkout where
   buyer : Personal.Input
   item : Purchase
   onlyPersonalPurchaseForEligible540AndLedgerComplete : Bool
   deliverySellerRoleAndUseTaxPaymentsVerifiedNoRentalOrOtherLevies : Bool
   deriving Repr,ToJson,FromJson

def personalCheckout (x : Checkout) :=
    x.onlyPersonalPurchaseForEligible540AndLedgerComplete &&
    x.deliverySellerRoleAndUseTaxPaymentsVerifiedNoRentalOrOtherLevies &&
    !x.item.usedInTrade &&
    ordinary {x.item with transactionAtFirstUse:={x.item.transactionAtFirstUse with dischargedUseCents:=0}}

def thisListing (m : Marketplace) : Listing := ⟨⟨m,true,none⟩,true,true,false,false⟩

theorem marketplace_or_underlying_seller (m : Marketplace) :
   marketplaceRetailer m ↔ owes false (thisListing m) = .platform := by
   simp [owes,thisListing,marketplaceRetailer,registered,acceptedError,
     facilitatedRetail,countsForRegistration,coveredPlatform];grind

def actuals (x : Checkout) (d : Duty) : Purchases :=
   ⟨x.buyer,if d.buyerUseOutstanding=0 then [] else [x.item],false,false,
         x.onlyPersonalPurchaseForEligible540AndLedgerComplete⟩

structure CheckoutResult where
   collector : Responsible
   duty : Duty
   household : Filed
   deriving Repr,ToJson

def checkout (x : Checkout) : Except String CheckoutResult :=
    if !personalCheckout x then .error "Check household use, delivery, seller and payment history."
    else match x.item.transactionAtFirstUse.platform,Retail.calculate (preparedSale x.item) with
    | none,_ => .error "Supply marketplace activities and both parties' sales and contacts."
    | _,.error e => .error e
    | some m,.ok d =>
        if d.buyerUseOutstanding>0 && x.item.transactionAtFirstUse.dischargedUseCents>0 then
           .error "Reconcile the partial California payment separately."
        else (PurchaseTax.file (actuals x d)).map (fun f => ⟨owes false (thisListing m),d,f⟩)

theorem purchased_through_platform (s : Checkout) (r : CheckoutResult)
     (h : checkout s = .ok r) :
   personalCheckout s ∧ ∃ m, s.item.transactionAtFirstUse.platform=some m ∧
     Retail.calculate (preparedSale s.item)=.ok r.duty ∧
     r.collector=owes false (thisListing m) ∧ PurchaseTax.file (actuals s r.duty)=.ok r.household := by
   unfold checkout at h
   split at h <;> try contradiction
   split at h <;> try contradiction
   split at h <;> try contradiction
   rename_i m d hm hd permission
   cases f : PurchaseTax.file (actuals s d) <;> simp [Except.map,f] at h
   cases h
   exact ⟨by grind,m,hm,hd,rfl,f⟩

theorem receipt_and_duty (s : Transaction2025) (r : Duty) (hd : Retail.calculate s = .ok r) :
    r=duties r.tax s ∧ s.dischargedUseCents≤r.tax.netCents := by
   unfold Retail.calculate at hd
   simp only [Bind.bind,Except.bind] at hd
   repeat' first | contradiction | split at hd
   all_goals cases hd; simp [duties]; grind

theorem exactly_one_household_charge (s : Checkout) (r : CheckoutResult)
     (h : checkout s = .ok r) :
    (r.duty.sellerIsPlatform ↔ r.collector = .platform) ∧
    r.duty.buyerUseOutstanding+s.item.transactionAtFirstUse.dischargedUseCents=r.duty.tax.netCents ∧
    r.duty.retailerSalesLiability=0 ∧
    Personal.calculate s.buyer = .ok r.household.income ∧
    r.household.netTaxPlusReportedUse=r.household.income.netTax+r.household.reported ∧
    (r.duty.buyerUseOutstanding=0 → (actuals s r.duty).items=[]) := by
    obtain ⟨base,m,hm,hd,claim,form⟩ := purchased_through_platform s r h
    obtain ⟨inc,net,_⟩ := both_and_91 _ _ form
    obtain ⟨t,limit⟩ := receipt_and_duty _ _ hd
    have site : (preparedSale s.item).site = .purchasedOutsideUsedHere := by
       simp [personalCheckout,ordinary] at base
       change s.item.transactionAtFirstUse.site = .purchasedOutsideUsedHere
       grind
    have seller := discharge r.duty.tax (preparedSale s.item) site limit
    rw [←t] at seller
    refine ⟨?_,seller.1,seller.2,inc,net,?_⟩
    · rw [claim,t]
      simpa [duties,preparedSale,hm] using marketplace_or_underlying_seller m
    · intro noBalance; simp [actuals,noBalance]

def onlineShopper (volumeExtra paid : Nat) : Checkout :=
   let z := (splitSales volumeExtra).1
   let m := {Cases.market with nexus:={Cases.outSeller 0 with stateDeliveries:=z,inOrDeliveredState:=z}}
   let p := PurchaseTax.item 1 200000
   let s := {p.transactionAtFirstUse with platform:=some m,dischargedUseCents:=paid}
   ⟨(shopper [] false).taxpayer,{p with transactionAtFirstUse:=s},true,true⟩
end TaxLaw.RetailTransactionsLaw

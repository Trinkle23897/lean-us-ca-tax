import TaxLaw.InvoicePurchase
namespace TaxLaw.GoodsLaw
open Lean
open Retail (duties)
open California.Sales
def Calculation (x : Order) (b : Shops.FiguresTax) (t : California.Sales.Receipt) :=
    locationRate x.day x.location = some t.ratePPM ∧
    t.baseCents = charged x b ∧ t.partialBaseCents = 0 ∧
    t.grossCents = (charged x b*t.ratePPM+500000)/1000000 ∧
    t.creditCents = min t.grossCents (PurchaseTax.permittedPayment (asPurchase x b)) ∧
    t.creditCents+t.netCents=t.grossCents
theorem both_measures (x : Order) (b : Shops.FiguresTax) (r : Retail.Duty)
    (done : Retail.calculate (PurchaseTax.preparedSale (asPurchase x b)) = .ok r) :
    r = duties r.tax (PurchaseTax.preparedSale (asPurchase x b)) ∧ Calculation x b r.tax := by
   let t := PurchaseTax.preparedSale (asPurchase x b)
   have g : t.goods = .ordinary := rfl
   have a : Retail.salePrice t.price = charged x b := by
     simp [t,asPurchase,PurchaseTax.preparedSale,Retail.salePrice,Retail.freightExclusion]
   change Retail.calculate t = _ at done
   unfold Retail.calculate at done
   simp [g,a,Retail.treatment,Bind.bind,Except.bind] at done
   split at done <;> try contradiction
   split at done <;> try contradiction
   split at done <;> try contradiction
   split at done <;> try contradiction
   cases done
   constructor
   · rfl
   · rename_i v hv _
     change Calculation x b v
     unfold compute at hv
     cases e : locationRate t.date t.location <;> simp [e,exempt,afterOtherTax,gross] at hv
     split at hv <;> try contradiction
     cases hv
     simp only [Calculation]
     have p : t.paidToOtherState = PurchaseTax.permittedPayment (asPurchase x b) := rfl
     change locationRate x.day x.location = _ at e
     rw [←p]
     grind

theorem credit_equals_assessment (x : Order) (v : Posting) (a : Levy) (ok : post x = .ok v)
    (equal : VehicleFlow.total (levies a) = v.sellerAndBuyer.tax.grossCents) :
    ∃ r, relief (creditsFor x a) = some r ∧ r.allowed = v.sellerAndBuyer.tax.creditCents := by
   obtain ⟨cf,_,_,d,_⟩ := same_invoice _ _ ok
   obtain ⟨_,_,_,_,_,e,_⟩ := both_measures _ _ _ d
   obtain ⟨h,p⟩ := matching_payments x v.amounts a cf
   simp [relief,h,p,VehicleFlow.distribute,e]
   exact congrArg (fun n => min n _) equal
theorem balance_when_used (x : Order) (v : Posting) (ok : post x = .ok v)
    (site : x.site = .purchasedOutsideUsedHere) :
   debts (caPayments x v.sellerAndBuyer.tax.netCents) = some (v.sellerAndBuyer.buyerUseOutstanding,0) ∧
       v.sellerAndBuyer.retailerSalesLiability = 0 := by
   obtain ⟨e,_⟩ := both_measures _ _ _ (same_invoice _ _ ok).2.2.2.1
   rw [e];simp [duties,PurchaseTax.preparedSale,asPurchase,site,debts,caPayments,separateRelease,
        VehicleFlow.obligations,VehicleFlow.brokerRelease,VehicleFlow.brokerDebt,provenPaid,Nat.sub_sub]
theorem at_counter (x : Order) (v : Posting) (ok : post x = .ok v) (site : x.site = .soldAndTakenHere) :
  v.sellerAndBuyer.retailerSalesLiability = v.sellerAndBuyer.tax.netCents ∧
    v.sellerAndBuyer.requiredUseCollection = 0 ∧ v.sellerAndBuyer.buyerUseOutstanding = 0 := by
  obtain ⟨eq,_⟩ := both_measures _ _ _ (same_invoice _ _ ok).2.2.2.1
  rw [eq]
  exact Retail.no_duplicate_tax _ _ site
end TaxLaw.GoodsLaw

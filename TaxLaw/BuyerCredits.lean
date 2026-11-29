import TaxLaw.RetailWorksheet
namespace TaxLaw.PurchaseTax
open Lean
open California California.Sales Retail

theorem credit_on_property (d : Date) (address : Location) (price paid : Nat)
    (r : California.Sales.Receipt)
    (done : compute ⟨d,address,.taxableUse,price,.ordinary,paid⟩ = .ok r) :
    r.baseCents = price ∧ r.creditCents = min r.grossCents paid ∧
      r.creditCents+r.netCents = r.grossCents := by
  unfold compute at done
  cases h : locationRate d address <;> simp [h,exempt,afterOtherTax] at done
  cases done; simp; omega

theorem per_property (p : Purchase) (r : Row) (ok : retailRow p = .ok r) :
    r.tax.baseCents = Retail.salePrice p.transactionAtFirstUse.price ∧
    r.tax.creditCents = min r.tax.grossCents (permittedPayment p) ∧
    r.tax.creditCents + r.tax.netCents = r.tax.grossCents := by
  obtain ⟨ord,d,h,tax,_⟩ := use_row _ _ ok
  have g : p.transactionAtFirstUse.goods = .ordinary := by unfold ordinary at ord; grind
  have s : p.transactionAtFirstUse.site = .purchasedOutsideUsedHere := by unfold ordinary at ord; grind
  unfold Retail.calculate preparedSale at h
  simp [g,s,Retail.treatment,Bind.bind,Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rw [← tax]
  exact credit_on_property p.transactionAtFirstUse.date p.transactionAtFirstUse.location _ _ _ (by assumption)
end TaxLaw.PurchaseTax

import TaxLaw.ChargesForGoods
namespace TaxLaw.GoodsLaw
open Lean
open Shops (Figures FiguresTax)
def valueTerms (x : Figures) (v : Nat) : Prop :=
   match x.rights with
   | none => v = 0
   | some p => PhysicalValue p v
def refundTerms (x : Figures) (v : Nat) : Prop :=
   match x.returned with
   | none => v = 0
   | some p => ReturnsMeasure p v
def Itemized (q : Figures) (r : FiguresTax) :=
    let p := q.ordinary
    let line := p.money+p.nonCashAndCredits+p.servicesPartOfSale+p.freight
    let haul := if q.landfillSeparateReasonableOrOnlyTransport then 0 else q.landfillCharge
    let allow := if q.noPriorUseOtherThanStockDemonstrationOrDisplayAndElected
                then q.costPreviouslyTaxedForNonResale else 0
    valueTerms q r.valueFromTransferCents ∧ refundTerms q r.returnsCents ∧
    r.ordinaryChargeCents = line-(p.cashDiscountTaken+Retail.freightExclusion p)+haul ∧
    r.includedTaxesCents = assessableTaxes q.taxes ∧
     r.salesPriceCents = r.ordinaryChargeCents+r.includedTaxesCents+r.valueFromTransferCents-r.returnsCents ∧
     r.receiptsCents = r.salesPriceCents-allow ∧ (r.vendorRefundBarred ↔ 0 < allow)
theorem full_account (x : Figures) (r : FiguresTax) :
     Shops.accounts x = r ↔ Itemized x r := by
    have v (n : Nat) : valueTerms x n ↔ (x.rights.map Shops.valued).getD 0 = n := by
      cases k : x.rights <;> simp [valueTerms,←values_in_order,k,eq_comm]
    have f (n : Nat) : refundTerms x n ↔ (x.returned.map Shops.excludeReturn).getD 0 = n := by
      cases k : x.returned <;> simp [refundTerms,←return_with_cost,k,eq_comm]
    cases r
    simp only [Itemized,Shops.accounts,v,f,additive_lines,FiguresTax.mk.injEq,Retail.salePrice]
    grind
def basis (sale : Bool) (x : Invoice) :=
   if documented sale x then some (Shops.accounts (figures sale x)) else none
def Accounted (sale : Bool) (x : Invoice) (r : FiguresTax) :=
    documented sale x ∧ Itemized (figures sale x) r
theorem disjoint_amounts (sale : Bool) (x : Invoice) (r : FiguresTax) :
    basis sale x = some r ↔ Accounted sale x r := by
   simp [basis,Accounted,full_account]
theorem no_unlisted_expense (sale : Bool) (x : Invoice) (n : Nat) :
    basis sale {x with sellerOtherCostsNotSeparatelyCharged := n} = basis sale x := rfl
theorem sale_versus_use (sale : Bool) (x : Invoice) (r : FiguresTax) (ok : basis sale x = some r) :
   (r.vendorRefundBarred ↔ sale ∧ DeductibleCost x.earlierPurchase ∧ 0 < x.earlierPurchase.propertyCost) ∧
    r.receiptsCents+(if r.vendorRefundBarred then x.earlierPurchase.propertyCost else 0) = r.salesPriceCents := by
    obtain ⟨f,a⟩ := (disjoint_amounts _ _ _).mp ok
    have e := (full_account _ _).mpr a
    simp only [documented,Shops.validAccount,e,Bool.and_eq_true] at f
    obtain ⟨_,_,_,_,_,u,b⟩ := a
    simp only [figures,←other_than_resale] at *
    grind
theorem absorption_evidence (x : Invoice) (n : Nat) (sx : x.salesTaxIncludedInMoney ≤ x.ordinary.money) :
    (figures true x).ordinary.money = n ↔
       (x.proofOfAddedAndNotAbsorbed1656point1 ∧ n+x.salesTaxIncludedInMoney = x.ordinary.money) ∨
       (¬x.proofOfAddedAndNotAbsorbed1656point1 ∧ n = x.ordinary.money) := by
    unfold figures salesReimbursement;grind
end TaxLaw.GoodsLaw

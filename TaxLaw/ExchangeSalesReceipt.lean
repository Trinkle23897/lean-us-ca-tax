import TaxLaw.InternationalFlightFuel
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California
/-! A §6355 transaction with tax-exclusive prices. Separately asserted
facts cover situs, any creditable use tax and ordinary treatment of the
non-qualifying merchandise. -/
structure CoinInvoice where
 trade : Exchange
 date : Date
 location : Sales.Location
 side : Sales.Kind
 otherRulesSettled : Bool
 creditableUseTaxCents : Nat
 deriving Repr,ToJson,FromJson

def taxableInvoice (x : CoinInvoice) : Sales.Transaction :=
 ⟨x.date,x.location,x.side,(metalBase x.trade).net,.ordinary,x.creditableUseTaxCents⟩

def metalCheckout (x : CoinInvoice) : Option Sales.Receipt :=
 if x.otherRulesSettled then (Sales.compute (taxableInvoice x)).toOption else none

def statedBill (x : CoinInvoice) (rate : Nat) : Sales.Receipt :=
 let basis := (metalBase x.trade).net
 let due := (basis * rate + 500000)/1000000
 let credit := min due x.creditableUseTaxCents
 ⟨rate,basis,0,due,credit,due-credit⟩

theorem metals_at_register (x : CoinInvoice) (r : Sales.Receipt) :
 metalCheckout x=some r ↔ x.otherRulesSettled ∧
   (x.side = .taxableUse ∨ x.creditableUseTaxCents=0) ∧
   Sales.locationRate x.date x.location=some r.ratePPM ∧
   r=statedBill x r.ratePPM := by
 have cap (k j : Nat) : k-(k-min k j)=min k j := by omega
 have rate (n : Nat) : (statedBill x n).ratePPM=n := rfl
 have raw : metalCheckout x =
    if x.otherRulesSettled && (x.side == .taxableUse || x.creditableUseTaxCents == 0)
    then (Sales.locationRate x.date x.location).map (statedBill x) else none := by
   cases loc : Sales.locationRate x.date x.location <;>
     cases h : x.side <;> cases fee : x.creditableUseTaxCents <;>
     simp [metalCheckout,taxableInvoice,Sales.compute,loc,h,fee,Sales.gross,Sales.afterOtherTax,
            Sales.exempt,statedBill,Except.toOption,cap] <;> (try intro _) <;> rfl
 rw [raw]
 cases Sales.locationRate x.date x.location <;> simp <;> grind

theorem excluded_cents_conserved (x : CoinInvoice) (r : Sales.Receipt)
    (calculated : metalCheckout x=some r) :
 r.baseCents+(metalBase x.trade).excluded=priceOf x.trade.lotsInOneTransaction := by
 have base := ((metals_at_register x r).mp calculated).2.2.2
 rw [base]
 exact ((metals_and_ordinary_goods x.trade _).mp rfl).2.2.2

def metalSale (increment : Nat) : CoinInvoice :=
 ⟨discountMetal increment,⟨2025,7,15⟩,.verifiedAllIn 97500,.retailSale,true,0⟩

theorem single_cent_boundary :
 (metalCheckout (metalSale 0)).map Sales.Receipt.netCents=some 23303 ∧
 (metalCheckout (metalSale 1)).map Sales.Receipt.netCents=some 4875 ∧
 (metalCheckout {metalSale 1 with creditableUseTaxCents:=200})=none ∧
 (metalCheckout {metalSale 1 with side:=.taxableUse,creditableUseTaxCents:=200}).map
    Sales.Receipt.netCents=some 4675 := by decide +kernel
end TaxLaw.SaleExemptionsLaw

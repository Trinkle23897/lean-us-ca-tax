import TaxLaw.BuyerCredits
namespace TaxLaw.PurchaseTax
open Lean
open California

def item (id amount : Nat) (trade := false) (p : Option OtherPayment := none) : Purchase :=
  ⟨id,{Cases.jewelry 0 with
         price := {money := amount},
         deliveryCountedCents := amount,inOrDeliveredCountedCents := amount},trade,p⟩

def shopper (xs : List Purchase) (e : Bool) : Purchases :=
  let tax := SALT.Ledger.mk true 5056 [] 0 0 none .income 0 0 none 0
  ⟨{Cases.baseline with localTaxes? := some tax},xs,e,false,true⟩

-- FTB booklet, use tax worksheet examples 1–3. Item prices come
-- from FTB. Rate, place of first use, income and filing facts
-- in these exercises are synthetic.
def tv := shopper [item 1 200000] true
def threeSmall := shopper [item 1 30000,item 2 50000,item 3 25000] true
def mixed (trade : Bool) := shopper [item 1 100000,item 2 90000,item 3 40000 trade] true
def paidAcross (estimate before : Bool) : Purchases :=
  let paid := OtherPayment.mk ⟨2025,8,1⟩ before true 11000
  shopper [item 1 100000 false (some paid),item 2 90000,item 3 40000] estimate
def aggregate := shopper [item 1 100252,item 2 100252] false

set_option maxRecDepth 100000 in
theorem h540_examples :
    let read := fun x => (file x).toOption.map (fun r => (r.sheet.measuredDollars,r.sheet.fromTable,r.reported))
    read tv = some (195,0,195) ∧ read threeSmall = some (0,11,11) ∧
      read (mixed false) = some (98,11,109) ∧ read (mixed true) = some (137,11,148) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tax_pool :
    let read := fun x => (file x).toOption.map (fun r => (r.sheet.otherStateCredit,r.reported))
    read (paidAcross true true) = some (98,11) ∧
    read (paidAcross false true) = some (98,126) ∧
    read (paidAcross true false) = some (0,109) ∧
    (file aggregate).toOption.map (fun r => r.reported) = some 195 ∧
    (file aggregate).toOption.map (fun r => whole r.sheet.actualNetCents) = some 196 := by
  decide +kernel
end TaxLaw.PurchaseTax

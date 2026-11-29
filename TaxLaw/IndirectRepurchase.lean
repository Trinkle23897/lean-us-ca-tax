import TaxLaw.RedemptionSpecial
namespace TaxLaw.Sections
open Lean
open QSBS Norms
-- For §1202(c)(3) both redemption paths apply even where
-- later classified as an exchange under §302. Amount already
-- net of §304(b)(3) carveouts. No ordinary redemption exception.
structure CrossSale where
  companyHeld : Whose
  control : Chain
  day : Date
  considerationDollars304 : Nat
  investorOrRelatedPerson : Bool
  relatedValueBefore : Nat
  companyValueBefore : Nat
  deriving Repr,ToJson,FromJson

def attributesTo (x : CrossSale) := whoRedeems x.control == some x.companyHeld
def deemed (x : CrossSale) : Purchase :=
  ⟨x.day,x.considerationDollars304,x.considerationDollars304,x.investorOrRelatedPerson,
    x.companyValueBefore,x.relatedValueBefore,.ordinary⟩
def enterPurchase (x : CrossSale) (s : Stock) :=
  if attributesTo x then {s with purchases := deemed x :: s.purchases} else s

theorem deemed_in_either_window (x : CrossSale) (s : Stock) (relatedOnly : Bool) :
    let there := attributesTo x
    let onTime := relevant s.issued relatedOnly (deemed x)
    Quoted.interpret (.directive deemedRepurchase) (some true) (conveyed (some there) none) =
       yesEntry .affirm there ∧
    (((enterPurchase x s).purchases.filter (relevant s.issued relatedOnly)).map Purchase.value).sum =
       (if there && onTime then x.considerationDollars304 else 0) +
       ((s.purchases.filter (relevant s.issued relatedOnly)).map Purchase.value).sum := by
  refine ⟨sufficient_effect deemedRepurchase .ifLead _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  unfold enterPurchase
  cases h : attributesTo x <;> cases w : relevant s.issued relatedOnly (deemed x) <;>
    simp [w] <;> rfl

structure Founder where
  event : CrossSale
  original : Stock
  wages : Nat
  onlyRelevantIssuerCashTransferAtFairValueAndAllAttributionSettled : Bool
  deriving Repr,ToJson,FromJson
structure StockResult where
  treatedAsRedeeming : Option Whose
  postedDollars : Nat
  individualsReturn : Personal.Output
  deriving Repr,ToJson

def constructiveSale (q : Founder) : Except String StockResult := do
  let x := q.event
  let c := x.control
  if !q.onlyRelevantIssuerCashTransferAtFairValueAndAllAttributionSettled ||
      !x.day.valid || x.day.stamp > q.original.sold.stamp ||
      [c.issuedControlsBuyer,c.sellersInIssuer,c.sellersInBuyer].any (fun a =>
         a.valueBP > 10000 || a.voteBP > 10000) || !q.original.purchases.isEmpty then
    throw "Resolve a single cash stock purchase, ownership and attribution on both sides, §304 exclusions and all other issue-period redemptions"
  let stock := enterPurchase x q.original
  let t ← Personal.calculate {Markets.pay q.wages with smallStock := some stock}
  return ⟨whoRedeems c,(stock.purchases.map Purchase.paid).sum,t⟩

-- Common control is absent. Thresholds give two independent
-- tests, ownership of buyer and 5% of value at period opening.
def founderAfter (vote paid : Nat) : Founder :=
  let s := {Cases.startup ⟨2017,5,20⟩ with gain := 400000}
  let chain : Chain := ⟨⟨vote,3000⟩,⟨1000,1000⟩,⟨100,100⟩,true⟩
  let t : CrossSale := ⟨.issuer,chain,⟨2017,6,2⟩,paid,false,0,1020000⟩
  ⟨t,s,85000,true⟩
end TaxLaw.Sections

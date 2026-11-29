import TaxLaw.PaymentOrder
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
-- Historical ordinary rates per million for a resolved tax point.
-- Use events with different dates of purchase and first liability near
-- a statutory change need transition rules before choosing the point.
def statedRate (sale : Bool) (d : Nat) :=
  if d < 19350701 then if sale && 19330801 ≤ d then 25000 else 0
  else if d < 19430701 then 30000
  else if d < 19490701 then 25000
  else if d < 19670801 then 30000
  else if d < 19720701 then 40000
  else if d < 19730701 then 37500
  else if d < 19731001 then 47500
  else if d < 19740401 then 37500
  else 47500
def OrdinarySchedule (sale : Bool) (d p : Nat) :=
    (p=0 ∧ (d<19330801 ∨ (¬sale ∧ d<19350701))) ∨
    (p=25000 ∧ ((sale ∧ 19330801 ≤ d ∧ d < 19350701) ∨ (19430701 ≤ d ∧ d < 19490701))) ∨
    (p=30000 ∧ ((19350701 ≤ d ∧ d < 19430701) ∨ (19490701 ≤ d ∧ d < 19670801))) ∨
    (p=40000 ∧ 19670801 ≤ d ∧ d < 19720701) ∨
    (p=37500 ∧ ((19720701 ≤ d ∧ d < 19730701) ∨ (19731001 ≤ d ∧ d < 19740401))) ∨
    (p=47500 ∧ ((19730701 ≤ d ∧ d < 19731001) ∨ 19740401 ≤ d))
theorem piecewise_rates (s : Bool) (d k : Nat) :
     statedRate s d = k ↔ OrdinarySchedule s d k := by
  unfold statedRate OrdinarySchedule;grind
structure Transaction where
    day : Date
    goodsAtRetailHereByRetailer : Bool
    goodsFromRetailerForUseHereAndConsumedHere : Bool
    receipts : Nat
    salesPrice : Nat
    deriving Repr,ToJson,FromJson
def inClass (s : Bool) (x : Transaction) :=
    if s then x.goodsAtRetailHereByRetailer else x.goodsFromRetailerForUseHereAndConsumedHere
def amount (s : Bool) (x : Transaction) := if s then x.receipts else x.salesPrice
def ordinaryRate (s : Bool) (d : Date) :=
   if SalesAct.temporary5 d then 50000 else statedRate s d.stamp
def afterOverride (s : Bool) (x : Transaction) : Option (Option (Nat × Nat)) :=
  if !x.day.valid || x.day.stamp == 19910101 then none
  else let r := ordinaryRate s x.day
       some (if inClass s x && r > 0 then some (amount s x,r) else none)
def RateHistory (s : Bool) (x : Transaction) (n : Nat) :=
   if 19891201 ≤ x.day.stamp ∧ x.day.stamp < 19910101 then n = 50000
   else OrdinarySchedule s x.day.stamp n
def Imposed (s : Bool) (x : Transaction) (v : Option (Nat × Nat)) :=
   x.day.valid ∧ x.day.stamp ≠ 19910101 ∧
   (∀ q, v = some q ↔
      ((s ∧ x.goodsAtRetailHereByRetailer ∧ q.1=x.receipts) ∨
       (¬s ∧ x.goodsFromRetailerForUseHereAndConsumedHere ∧ q.1=x.salesPrice)) ∧
     0 < q.2 ∧ RateHistory s x q.2)
theorem measure_and_base_rate (s : Bool) (x : Transaction) (v : Option (Nat × Nat)) :
     afterOverride s x = some v ↔ Imposed s x v := by
   have k (n : Nat) : ordinaryRate s x.day = n ↔ RateHistory s x n := by
       unfold ordinaryRate RateHistory SalesAct.temporary5
       rw [←piecewise_rates];grind
   unfold afterOverride Imposed
   split
   · grind
   · have h := givesOption
       (if inClass s x && ordinaryRate s x.day > 0 then some (amount s x,ordinaryRate s x.day) else none)
       v (fun q => ((s ∧ x.goodsAtRetailHereByRetailer ∧ q.1=x.receipts) ∨
       (¬s ∧ x.goodsFromRetailerForUseHereAndConsumedHere ∧ q.1=x.salesPrice)) ∧
       0 < q.2 ∧ RateHistory s x q.2) (by
          rintro ⟨a,b⟩;rw [←k]; cases s <;> simp [amount,inClass] <;> grind)
     grind
theorem ordinary_2025 (sale : Bool) (d : Date) (year : d.year = 2025) :
    ordinaryRate sale d = 47500 ∧
    ordinaryRate sale d + 2500 + 5000 + 5000 + 12500 = California.Sales.statewide := by
    have e := (SalesAct.expired d year false).1
    have b : 19740401 ≤ d.stamp := by unfold Date.stamp; omega
    have r : statedRate sale d.stamp = 47500 :=
       (piecewise_rates _ _ _).2 (by unfold OrdinarySchedule;grind)
    simp [ordinaryRate,e,r,California.Sales.statewide]
end TaxLaw.GoodsLaw

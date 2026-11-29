import TaxLaw.DistinctPayments
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
open VehicleFlow (Share Interstate)
deriving instance Repr,ToJson for Share
-- One taxpayer, one item. The four levies must have the same unit.
structure Levy where
    taxChapter3 : Nat
    part1point5 : Nat
    part1point6 : Nat
    section37021 : Nat
    deriving Repr,ToJson,FromJson
structure Prior where
    tax : PurchaseTax.OtherPayment
    partOnPeriodicRentForEarlierPeriod : Nat
    deriving Repr,ToJson,FromJson
structure MultiState where
   firstInState : Date
   coveredLeviesOnUse : Levy
   distinctTaxesOnSamePurchase : List Prior
   periodicRentalHere : Bool
   deriving Repr,ToJson,FromJson
def acceptable (x : MultiState) :=
   x.firstInState.valid2025 && x.distinctTaxesOnSamePurchase.all fun p =>
      p.tax.paidOn.valid && p.partOnPeriodicRentForEarlierPeriod ≤ p.tax.cents
def paidCredit (m : MultiState) (p : Prior) :=
  if PurchaseTax.allowedBefore m.firstInState p.tax then
       p.tax.cents-(if m.periodicRentalHere then p.partOnPeriodicRentForEarlierPeriod else 0)
  else 0
def OtherLevy (d : Date) (q : PurchaseTax.OtherPayment) :=
    q.salesUseOrReimbursementOnSamePropertyByStateLocalOrDC ∧
    (q.paidOn.stamp < d.stamp ∨ (q.paidOn.stamp = d.stamp ∧ q.priorToUseSameDay))
theorem separate_periods (x : MultiState) (p : Prior) (e : p.partOnPeriodicRentForEarlierPeriod ≤ p.tax.cents) :
   (OtherLevy x.firstInState p.tax →
     paidCredit x p + (if x.periodicRentalHere then p.partOnPeriodicRentForEarlierPeriod else 0) = p.tax.cents) ∧
   (¬OtherLevy x.firstInState p.tax → paidCredit x p = 0) := by
   unfold OtherLevy; rw [← PurchaseTax.nothing_later]; unfold paidCredit; grind
def levies (a : Levy) : Interstate := ⟨a.taxChapter3,a.part1point5,a.part1point6,a.section37021,0,false,0⟩
def pool (x : MultiState) := (x.distinctTaxesOnSamePurchase.map (paidCredit x)).sum
def relief (x : MultiState) :=
   if acceptable x then some (VehicleFlow.distribute (levies x.coveredLeviesOnUse) (pool x)) else none
def Proportional (x : MultiState) (v : Share) :=
   let t := x.coveredLeviesOnUse
   let total := t.taxChapter3+t.part1point5+t.part1point6+t.section37021
   acceptable x ∧ v.allowed ≤ total ∧ v.allowed ≤ pool x ∧ (v.allowed=total ∨ v.allowed=pool x) ∧
    v.denominator = max 1 total ∧ v.chapter3 = v.allowed*t.taxChapter3 ∧
    v.local1point5 = v.allowed*t.part1point5 ∧ v.district1point6 = v.allowed*t.part1point6 ∧
    v.other37021 = v.allowed*t.section37021
theorem payment_by_tax (x : MultiState) (v : Share) : relief x = some v ↔ Proportional x v := by
   cases v; simp [relief,VehicleFlow.distribute,levies,VehicleFlow.total,Proportional];grind
theorem exact_credit (x : MultiState) (v : Share) (h : relief x = some v) :
   let gross := VehicleFlow.total (levies x.coveredLeviesOnUse)
   v.chapter3 + v.local1point5 + v.district1point6 + v.other37021 = v.allowed * v.denominator ∧
   v.allowed + California.Sales.afterOtherTax gross (pool x) = gross := by
   simp [relief] at h
   rw [← h.2]
   exact VehicleFlow.allocation_preserves_credit _ _
end TaxLaw.GoodsLaw

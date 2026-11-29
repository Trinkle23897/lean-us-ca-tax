import TaxLaw.RevenueNotDouble
namespace TaxLaw.GoodsLaw
open Lean
open California
open SalesAct (Flight)
structure Recovery where
  pointOfSaleOrUse : Date
  subjectToRetailOrUseInState : Bool
  noticeFromFinance99006b : Option Date
  operator : Option Flight
  netOfRefunds : Nat
  deriving Repr,ToJson,FromJson
def remaining (z : Recovery) := z.noticeFromFinance99006b.all (fun d =>
       z.pointOfSaleOrUse.stamp < (SalesAct.nextQuarter (Statute.plusDays 90 d)).stamp)
def AirDeduction (z : Recovery) :=
    ∃ o, z.operator = some o ∧ ¬o.petroleumOrFuel ∧ o.principallyOutsideSaleCounty ∧
     o.directExclusiveAuthorizedCommonCarrier
theorem flight_merchandise (z : Recovery) :
    z.operator.any SalesAct.air ↔ AirDeduction z := by
    cases j : z.operator <;> simp [AirDeduction,j,SalesAct.air,and_assoc]
def fiscal (x : Recovery) :=
  if !x.pointOfSaleOrUse.valid || !x.noticeFromFinance99006b.all Date.valid then none
  else some (if x.subjectToRetailOrUseInState && x.pointOfSaleOrUse.stamp ≥ 20040701 &&
        remaining x && !x.operator.any SalesAct.air then some (2500,x.netOfRefunds) else none)
def Into99008OutsideProceeds (x : Recovery) :=
  x.subjectToRetailOrUseInState ∧ 20040701 ≤ x.pointOfSaleOrUse.stamp ∧
    (∀ d, x.noticeFromFinance99006b = some d →
       x.pointOfSaleOrUse.stamp < (SalesAct.nextQuarter (Statute.plusDays 90 d)).stamp) ∧ ¬AirDeduction x
theorem quarter_strictly_later (x : Recovery) (v : Option (Nat × Nat)) :
    fiscal x = some v ↔ x.pointOfSaleOrUse.valid ∧ x.noticeFromFinance99006b.all Date.valid ∧
      ((Into99008OutsideProceeds x ∧ v = some (2500,x.netOfRefunds)) ∨
           (¬Into99008OutsideProceeds x ∧ v = none)) := by
   cases j : x.noticeFromFinance99006b <;>
      simp [fiscal,Into99008OutsideProceeds,j,remaining,←flight_merchandise] <;> grind
def addPercent (p : Date × Bool) :=
   if p.1.valid then some (if SalesAct.recession p.1 p.2 then 10000 else 0) else none
theorem extended_one_year (p : Date × Bool) (v : Nat) :
    addPercent p = some v ↔ p.1.valid ∧
       v = if 20090401 ≤ p.1.stamp ∧
        (p.1.stamp < 20110701 ∨ (p.2 ∧ p.1.stamp < 20120701)) then 10000 else 0 := by
    cases h : p.2 <;> simp [addPercent,SalesAct.recession,h] <;> grind
end TaxLaw.GoodsLaw

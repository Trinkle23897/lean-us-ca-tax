import TaxLaw.CommitmentArea
namespace TaxLaw.FinancingLaw
open Lean
-- Gross medians and average prices must already have been
-- determined for the relevant areas and periods under §143(e),(f).
structure Medians where
 areaIncome : Nat
 statewideIncome : Nat
 usIncome : Nat
 newAreaPrice : Nat
 newUSPrice : Nat
 existingAreaPrice : Nat
 existingUSPrice : Nat
 deriving Repr,ToJson,FromJson
abbrev Fraction := Nat × Nat
def newRatio (x : Medians) : Fraction :=
 (x.newAreaPrice*x.usIncome,x.newUSPrice*x.areaIncome)
def resaleRatio (x : Medians) : Fraction :=
 (x.existingAreaPrice*x.usIncome,x.existingUSPrice*x.areaIncome)
def dist1 (p q : Fraction) := (p.1-p.2+(p.2-p.1))*q.2
def nearestOne (a b : Fraction) : Option Fraction :=
 if dist1 a b < dist1 b a || a.1*b.2==b.1*a.2 then some a
 else if dist1 b a < dist1 a b then some b else none
theorem nearer_or_identical (a b r : Fraction) :
 nearestOne a b=some r ↔
 ((dist1 a b<dist1 b a ∨ a.1*b.2=b.1*a.2) ∧ r=a) ∨
 (dist1 b a<dist1 a b ∧ a.1*b.2≠b.1*a.2 ∧ r=b) := by
 simp [nearestOne];grind
def housingRatio (x : Medians) : Option Fraction :=
 if [x.areaIncome,x.statewideIncome,x.usIncome,x.newAreaPrice,x.newUSPrice,x.existingAreaPrice,x.existingUSPrice].contains 0
 then none else nearestOne (newRatio x) (resaleRatio x)
theorem consistent_prices (x : Medians) (v : Fraction) :
 housingRatio x=some v ↔
 0<x.areaIncome ∧ 0<x.statewideIncome ∧ 0<x.usIncome ∧
 0<x.newAreaPrice ∧ 0<x.newUSPrice ∧ 0<x.existingAreaPrice ∧ 0<x.existingUSPrice ∧
 nearestOne (newRatio x) (resaleRatio x)=some v := by
 simp [housingRatio];grind

structure Household where
 data : Medians
 members : Nat
 familyIncome : Nat
 deriving Repr,ToJson,FromJson
def middle (x : Medians) := max x.areaIncome x.statewideIncome
def standardPercent (n : Nat) := if n<3 then 100 else 115
def raisedPercent (n : Nat) := if n<3 then 120 else 140
def costly (r : Fraction) : Bool := 5*r.1>6*r.2
def standardLimit (x : Household) := standardPercent x.members*middle x.data
def targetLimit (x : Household) := raisedPercent x.members*middle x.data
-- 0.2 is subtracted before multiplying by 100% or 115%.
-- Compare in hundredths of a dollar times five times the
-- denominator without rounding either price or either ratio.
def raisedLimit (x : Household) (r : Fraction) :=
 min (raisedPercent x.members*x.data.areaIncome*(5*r.2))
   (standardPercent x.members*x.data.areaIncome*(5*r.1-r.2))
structure IncomeReport where
 highCost : Bool
 passesOrdinary : Bool
 passesTargetRemainder : Bool
 deriving DecidableEq,Repr,ToJson
def limits (x : Household) (r : Fraction) : IncomeReport :=
 let y:=100*x.familyIncome
 ⟨costly r, y≤standardLimit x || (costly r && y*(5*r.2)≤raisedLimit x r),
   decide (y≤targetLimit x)⟩
def examineFamily (x : Household) :=
 if x.members=0 then none else (housingRatio x.data).map (limits x)
theorem statutory_limits (x : Household) (r : Fraction) (v : IncomeReport) :
 limits x r=v ↔ (v.highCost ↔ 5*r.1>6*r.2) ∧
 (v.passesTargetRemainder ↔ 100*x.familyIncome≤targetLimit x) ∧
 (v.passesOrdinary ↔ 100*x.familyIncome≤standardLimit x ∨
   (5*r.1>6*r.2 ∧
   100*x.familyIncome*(5*r.2)≤raisedPercent x.members*x.data.areaIncome*(5*r.2) ∧
   100*x.familyIncome*(5*r.2)≤standardPercent x.members*x.data.areaIncome*(5*r.1-r.2))) := by
 cases v; simp [limits,costly,raisedLimit];grind
theorem ordinary_and_target (x : Household) (v : IncomeReport) :
 examineFamily x=some v ↔ x.members>0 ∧ ∃ r, housingRatio x.data=some r ∧ limits x r=v := by
 cases h:housingRatio x.data <;> simp [examineFamily,h] <;> grind
def testMedian (existing : Nat) : Medians := ⟨100000,90000,100000,150,100,existing,100⟩
end TaxLaw.FinancingLaw

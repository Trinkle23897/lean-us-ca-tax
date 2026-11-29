import TaxLaw.GrossBeforeAndAfter
namespace TaxLaw.StockExclusionLaw
open Lean
open California (Date)
/-- Dates after all applicable tacking and suspensions have been
    resolved. This interval uses no February 29 holding-day convention.
    Only the portion separately certified under §1202(a)(2) may use
    the historical empowerment-zone rate. -/
structure Interval where
 firstBy1223 : Date
 disposed : Date
 periodStarts : Date
 qualifiedNonCorporatePortion : Bool
 separatelyTestedZonePortion : Bool
 deriving Repr,FromJson,ToJson
def intervalOK (x : Interval) :=
 x.firstBy1223.valid && x.disposed.valid && x.periodStarts.valid &&
 x.firstBy1223.stamp>19930810 && x.firstBy1223.stamp≤x.disposed.stamp &&
 x.periodStarts.stamp≤x.disposed.stamp && x.disposed.stamp<x.periodStarts.stamp+10000 &&
 !(x.firstBy1223.month==2 && x.firstBy1223.day==29)

def newYears (version : Bool) (q : Interval) :=
 version && q.periodStarts.stamp>20250704 && q.firstBy1223.stamp>20250704
def rate (version : Bool) (q : Interval) :=
 let f:=q.firstBy1223.stamp
 let d:=q.disposed.stamp
 if !q.qualifiedNonCorporatePortion then 0
 else if newYears version q || f≤20250704 then Assets.exclusionRate f d q.separatelyTestedZonePortion
 else if d>f+50000 then 100 else 0
def percentage (version : Bool) (q : Interval) :=
 if intervalOK q then some (rate version q) else none

def newPercent (years : Nat) :=
 if years<3 then 0 else if years<4 then 50 else if years<5 then 75 else 100
def table (version : Bool) (q : Interval) :=
 let f:=q.firstBy1223.stamp
 let d:=q.disposed.stamp
 if !q.qualifiedNonCorporatePortion then 0
 else if newYears version q then newPercent ((d-f)/10000)
 else if d≤f+50000 then 0
 else if f>20100927 then 100
 else if f>20090217 then 75
 else if f>20001221 && q.separatelyTestedZonePortion then 60 else 50
set_option maxHeartbeats 2200000 in
theorem rates_by_anniversary (v : Bool) (q : Interval) (p : Nat) :
 percentage v q=some p ↔ intervalOK q ∧ p=table v q := by
 by_cases t:intervalOK q
 · have h:q.firstBy1223.stamp>19930810:=by simp [intervalOK] at t; grind
   have n:newYears v q → q.firstBy1223.stamp>20250704:=by simp [newYears]
   simp only [percentage,t,↓reduceIte,true_and,Option.some.injEq]
   suffices rate v q=table v q by grind
   simp only [rate,table,newPercent,Assets.exclusionRate,QSBS.tier]
   grind
 · simp [percentage,t]
theorem same_until (q : Interval) (h : q.periodStarts.stamp≤20250704 ∨ q.firstBy1223.stamp≤20250704) :
 percentage false q = percentage true q := by
 have p : newYears false q=newYears true q:=by simp [newYears];grind
 simp [percentage,rate,p]
def three (k : Nat) : Interval := ⟨⟨2025,7,5⟩,⟨2028,7,k⟩,⟨2028,1,1⟩,true,false⟩
theorem first_at_three :
 percentage true (three 5)=some 50 ∧ percentage true (three 4)=some 0 ∧
 percentage false (three 5)=some 0 := by decide +kernel
end TaxLaw.StockExclusionLaw

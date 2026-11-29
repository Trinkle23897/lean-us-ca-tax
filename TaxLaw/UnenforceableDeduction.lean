import TaxLaw.ExtraordinaryDividends
import TaxLaw.CompanyDistributions
namespace TaxLaw.ReplacementLaw
open Lean
open DRD (Stake Holding)
open California (Date)
-- §24402(d) prints 90 and 180 days. §246(c) ordinarily uses 91 and 181.
-- This *comparison* never confers the state deduction.
structure PrintedDividend where
  excluding1504a4 : Stake
  countedInChapterTwoTwoPointFiveOrThree : Nat
  substantiallyRelatedPayments : Nat
  periodExcluding1223_4 : Holding
 deriving Repr,ToJson,FromJson
def interval (h : Holding) :=
 let ex:=civilDay h.exDividend
 let n:=DRD.needed false h
 (min (civilDay h.disposedOrHeldThrough+1) (ex+n))-
    max (civilDay h.acquired+1) (ex-n)
def agrees (x : PrintedDividend) :=
 let h:=x.periodExcluding1223_4
 DRD.validStake x.excluding1504a4 && h.exDividend.valid2025 && DRD.valid false h &&
 h.uncountableDaysInWindow≤interval h
def printedOnly (p : PrintedDividend) :=
 if agrees p then
  let h:=p.periodExcluding1223_4
  let allowed:=if interval h-h.uncountableDaysInWindow>DRD.needed false h
    then p.countedInChapterTwoTwoPointFiveOrThree-p.substantiallyRelatedPayments else 0
  some (DRD.ordinaryCA p.excluding1504a4 allowed)
 else none
theorem cannot_deduct_in_2025 (p : PrintedDividend) (v : Nat × Nat) :
 printedOnly p=some v ↔ agrees p ∧ v.2=0 ∧
 (let s:=p.excluding1504a4
  let h:=p.periodExcluding1223_4
  v.1=if DRD.needed false h+h.uncountableDaysInWindow<interval h then
   DRD.ratio (if 5000<min s.voteBP s.valueBP then 100 else if 2000≤min s.voteBP s.valueBP then 80 else 70)
      100 (p.countedInChapterTwoTwoPointFiveOrThree-p.substantiallyRelatedPayments)
  else 0) := by
 have rate (s : Stake) : (if DRD.held s 5001 then 100 else if DRD.held s 2000 then 80 else 70 : Nat)=
     (if 5000<min s.voteBP s.valueBP then 100 else if 2000≤min s.voteBP s.valueBP then 80 else 70):=by
       simp [DRD.held];grind
 have zero (p : Nat) : DRD.ratio p 100 0=0:=by simp [DRD.ratio]
 rcases v with ⟨s,a⟩
 simp only [printedOnly,DRD.ordinaryCA,DRD.printed24402,rate];grind
structure Window1998 where
 actAddingE : Date
 receiptOrAccrual : Date
 recordOn : Option Date
 continuousStockAnd246c4SinceJan1 : Bool
 endedAndReestablished : Bool
 deriving ToJson,FromJson,Repr
def times (s : Window1998) :=
 [s.actAddingE,s.receiptOrAccrual,ISO.afterMonths s.actAddingE 24].all Date.valid &&
 s.recordOn.all (·.valid)
def grandfather (s : Window1998) :=
 s.continuousStockAnd246c4SinceJan1 && !s.endedAndReestablished &&
 s.receiptOrAccrual.stamp<(ISO.afterMonths s.actAddingE 24).stamp &&
 s.recordOn.any (fun p=>civilDay p≤civilDay s.actAddingE+30)
def after1998 (s : Window1998) :=
 if times s then some (civilDay s.actAddingE+30<civilDay s.receiptOrAccrual && !grandfather s) else none
theorem history_window_only (s : Window1998) (v : Bool) :
 after1998 s=some v ↔ times s ∧ (v=true ↔
    civilDay s.receiptOrAccrual>civilDay s.actAddingE+30 ∧ (s.continuousStockAnd246c4SinceJan1 →
    ¬s.endedAndReestablished → s.receiptOrAccrual.stamp<(ISO.afterMonths s.actAddingE 24).stamp →
    ∀ d,s.recordOn=some d → civilDay s.actAddingE+30<civilDay d)) := by
 cases h:s.recordOn <;>simp [after1998,grandfather,h] <;>grind
def check20 (ca : Bool) (q : Stake × Bool) :=
 if DRD.validStake q.1 then some (Payout.epSpecial q.1 (!ca && q.2)) else none
theorem special_earnings (ca : Bool) (q : Stake × Bool) (v : Bool) :
 check20 ca q=some v ↔ DRD.validStake q.1 ∧
 (v=true ↔ ¬ca ∧ q.2 ∧ max q.1.voteBP q.1.valueBP≥2000) := by
 simp [check20,Payout.epSpecial];grind
def invalidated : PrintedDividend :=
 ⟨⟨2000,2000⟩,100000,0,⟨⟨2025,1,1⟩,⟨2025,7,1⟩,⟨2025,10,20⟩,0,false⟩⟩
end TaxLaw.ReplacementLaw

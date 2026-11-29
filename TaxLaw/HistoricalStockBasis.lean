import TaxLaw.GainBasisAndLoss
namespace TaxLaw.ExchangeGainLaw
open Lean
/-- RTC §18036.5 prints (b)(4). The last chaptered version
    (AB 1412 §1, Stats 2013 ch. 546) instead places the
    ordered reduction in (b)(3). Never auto-correct the reference.
    Require an independently established nonrecognition amount and
    decision on the applicable version. Fields on replacements refer
    only to the former state requirements in this question. -/
structure PriorStock where
 sold : California.Date
 versionsAndCrossReferenceResolved : Bool
 nonrecognitionUnderFormer18038dot5 : Nat
 replacementLotsInOrder : List Roll.Replacement
 deriving Repr,ToJson,FromJson
def wasEligible (x : PriorStock) :=
 let s:=x.sold
 let ys:=x.replacementLotsInOrder
 s.valid && 19970805<s.stamp && s.stamp<20130101 &&
   x.versionsAndCrossReferenceResolved && x.nonrecognitionUnderFormer18038dot5>0 &&
   Roll.ordered ys && ys.all (fun p=>p.date.valid && p.previouslyUsedCost==0 &&
     (!Roll.window s p.date || p.qsbsFirstSixAndRedemptions.isSome)) &&
   x.nonrecognitionUnderFormer18038dot5≤Roll.costTotal s ys
def amountsUsed (x : PriorStock) :=
 (Roll.assign x.sold x.nonrecognitionUnderFormer18038dot5 x.replacementLotsInOrder).map (·.deferred)
def priorStock (x : PriorStock) :=
 if wasEligible x then some (amountsUsed x) else none
theorem use_once_in_order (q : PriorStock) (v : List Nat) :
 priorStock q=some v ↔ wasEligible q ∧ v=amountsUsed q ∧
    q.sold.stamp<20130101 ∧ v.sum=q.nonrecognitionUnderFormer18038dot5 := by
 simp [priorStock,wasEligible,amountsUsed];grind [Roll.assigned_once]
def decemberShares : PriorStock :=
 ⟨⟨2012,12,31⟩,true,155000,[⟨⟨2013,1,1⟩,70000,0,some true⟩,⟨⟨2013,2,28⟩,100000,0,some true⟩]⟩
theorem last_good_day :
 priorStock decemberShares=some [70000,85000] ∧
 priorStock {decemberShares with sold:=⟨2013,1,1⟩}=none ∧
 priorStock {decemberShares with versionsAndCrossReferenceResolved:=false}=none := by decide +kernel
end TaxLaw.ExchangeGainLaw

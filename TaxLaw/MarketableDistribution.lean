import TaxLaw.LiquidInstruments
namespace TaxLaw.PropertyPartnerLaw
open Lean
/-- Current distribution, after any §704(c)(1)(B) adjustments,
    with nonbinding §732(a) cap for all ordinary bases. No own
    assets, deemed exchanges or special character shifts. -/
structure Quoted where
 outsideAdjusted : Nat
 actualMoney : Nat
 securityValue : Nat
 securityBasis : Nat
 liquidAfterExceptions : Nat
 partnerNetGainBefore : Nat
 partnerNetGainAfter : Nat
 securityIsInventoryOrReceivable : Bool
 otherValue : Nat
 otherBasis : Nat
 preContributionNet : Nat
 currentOnlyAfterPriorRules : Bool
 deriving Repr,FromJson,ToJson

def applicable (x : Quoted) :=
 x.currentOnlyAfterPriorRules && x.liquidAfterExceptions ≤ x.securityValue &&
   x.securityBasis+x.otherBasis ≤ x.outsideAdjusted-x.actualMoney
def moneyPart (x : Quoted) := x.liquidAfterExceptions-(x.partnerNetGainBefore-x.partnerNetGainAfter)
def rule737 (x : Quoted) :=
 min x.preContributionNet
    (x.otherValue+(x.securityValue-moneyPart x) - (x.outsideAdjusted-x.actualMoney-moneyPart x))

structure QuoteResult where
 treatedAsMoney : Nat
 cashGain : Nat
 securityGain : Nat
 ofWhichOrdinary : Nat
 extra737 : Nat
 stepUpOfRetainedAssets : Nat
 deliveredSecurityBasis : Nat
 retainedInterestBasis : Nat
 gainEntering734 : Nat
 deriving DecidableEq,Repr,ToJson

def portion (x : Quoted) :=
 let gain := x.actualMoney-x.outsideAdjusted
 let rest := x.outsideAdjusted-x.actualMoney
 let add := moneyPart x-rest
 let pre := rule737 x
 QuoteResult.mk (moneyPart x) gain add (if x.securityIsInventoryOrReceivable then add else 0)
    pre pre (x.securityBasis+add) (rest-x.securityBasis-x.otherBasis+pre) gain

def distribute (x : Quoted) := if applicable x then some (portion x) else none
def QuoteLaw (q : Quoted) (v : QuoteResult) :=
 applicable q ∧
 v.treatedAsMoney = moneyPart q ∧
 v.cashGain = q.actualMoney-q.outsideAdjusted ∧
 v.cashGain+v.securityGain = q.actualMoney+v.treatedAsMoney-q.outsideAdjusted ∧
 v.ofWhichOrdinary = (if q.securityIsInventoryOrReceivable then v.securityGain else 0) ∧
 v.extra737 = min q.preContributionNet
    ((q.securityValue+q.otherValue-v.treatedAsMoney) - (q.outsideAdjusted-(q.actualMoney+v.treatedAsMoney))) ∧
 v.stepUpOfRetainedAssets = v.extra737 ∧
 v.deliveredSecurityBasis = q.securityBasis+v.securityGain ∧
 v.retainedInterestBasis+q.actualMoney+q.otherBasis+v.deliveredSecurityBasis =
     q.outsideAdjusted+v.cashGain+v.securityGain+v.extra737 ∧
 v.gainEntering734 = v.cashGain
theorem only_once (q : Quoted) (v : QuoteResult) :
 distribute q = some v ↔ QuoteLaw q v := by
 by_cases h:applicable q=true
 · have a:q.securityBasis+q.otherBasis ≤ q.outsideAdjusted-q.actualMoney ∧ moneyPart q≤q.securityValue := by
     simp [applicable] at h;unfold moneyPart;omega
   have basis:q.outsideAdjusted + (q.actualMoney-q.outsideAdjusted) =
       (q.outsideAdjusted-q.actualMoney-q.securityBasis-q.otherBasis)+q.actualMoney+
       q.securityBasis+q.otherBasis := by omega
   have pre:rule737 q = min q.preContributionNet
       (q.securityValue+q.otherValue-moneyPart q - (q.outsideAdjusted-(q.actualMoney+moneyPart q))) := by
     unfold rule737
     congr 2 <;> omega
   have drawn:q.actualMoney-q.outsideAdjusted + (moneyPart q-(q.outsideAdjusted-q.actualMoney)) =
     q.actualMoney+moneyPart q-q.outsideAdjusted := by omega
   simp only [distribute,QuoteLaw,h,true_and,↓reduceIte,Option.some.injEq]
   constructor
   · rintro rfl
     refine ⟨rfl,rfl,drawn,rfl,pre,rfl,rfl,?_,rfl⟩
     simp only [portion]; clear drawn pre;omega
   · rcases v with ⟨t,g,s,o,p,k,d,i,j⟩
     rintro ⟨ht,hg,hs,ho,hp,hk,hd,hi,hj⟩
     dsimp only at ht hg hs ho hp hk hd hi hj
     subst t;subst g
     rw [←pre] at hp
     have es : s=moneyPart q-(q.outsideAdjusted-q.actualMoney) := by
       rw [←drawn] at hs
       exact Nat.add_left_cancel hs
     subst s;subst o;subst p;subst k;subst d;subst j
     simp only [portion,QuoteResult.mk.injEq,true_and,and_true]
     clear pre;omega
 · simp [distribute,QuoteLaw,h]

/-- 26 CFR 1.731-2(j), example 7. -/
def exampleSeven : Quoted :=
 ⟨100,0,120,100,120,5,0,false,20,0,100,true⟩
theorem corresponds_to_regulation :
 distribute exampleSeven = some ⟨115,0,15,0,25,25,115,25,0⟩ := by decide +kernel
end TaxLaw.PropertyPartnerLaw

import TaxLaw.RelatedImports
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Wear Change Delta CAEvent CAChange)
open California (Date)
deriving instance Repr,FromJson,ToJson for Wear,Change,CAEvent
def ordinaryChange : Delta → Option Int
 | .ordinary n=>some n | _=>none
/-- The dispatch below consumes an already verified adjustment
    under a separately cited section. It does not prove that section. -/
def oneDelta (f : Change) :=
 match f with
 | .wear d=>if d.benefitedExcludingChapter2>d.allowed then none else ordinaryChange (Disposition.change f)
 | .auto d u _=>if d.valid && u.valid && d.stamp≤u.stamp then ordinaryChange (Disposition.change f) else none
 | _=>ordinaryChange (Disposition.change f)
def FederalChange : Change → Int → Prop
 | .capital n e,v=>v=if e then 0 else n
 | .wear d,v=>d.benefitedExcludingChapter2≤d.allowed ∧ v= -(Disposition.requiredWear d:Int)
 | .distribution n b old,v=>v=if ¬old ∧ b then -(n:Int) else 0
 | .bond exempt n m,v=>v= -(if exempt then (n:Int) else m)
 | .commodityCredit n m,v=>v+m=(n:Int)
 | .mine616Research174or174Ac b a,v=>v= -(max a b:Int)
 | .disallowed268or272 n,v=>v=(n:Int)
 | .deducted59e n,v=>v= -(n:Int)
 | .substitute ns n,v=>v=n+ns.sum
 | .incorporated k x,v=>k∈Disposition.prescribed1016 ∧ x=some v
 | .auto d u t,v=> d.valid ∧ u.valid ∧ (ISO.afterMonths d 12).valid ∧ d.stamp≤u.stamp ∧
     v=if u.stamp≤(ISO.afterMonths d 12).stamp then -(t:Int) else 0
 | .heir _,_ | .mineral,_=>False
theorem taxable_asset_events (f : Change) (v : Int) :
 oneDelta f=some v ↔ FederalChange f v := by
 cases f <;> simp [oneDelta,Disposition.change,FederalChange,ordinaryChange,ISO.within]
 all_goals first | (solve | grind) | (rename_i k a; cases a <;>simp <;>grind)
def deductibleWear (x : Wear) :=
 if x.benefitedExcludingChapter2≤x.allowed then some (Disposition.requiredWear x) else none
def taxedWear (x : Wear) :=
 if x.stamp≥19520101 || x.old1020Election then x.benefitedExcludingChapter2 else x.allowed
def annualWear (x : Wear) :=
 if x.adoptedMethod then x.allowable else x.straightLine
theorem vintage_depreciation (x : Wear) (n : Nat) :
 deductibleWear x=some n ↔ x.benefitedExcludingChapter2≤x.allowed ∧
 (if x.exemptHolderOrApplicableOldInsurance ∨ x.stamp<19130301 then n=x.sustained
  else if x.pre1932DiscoveryOrPercentageRecomputed.isSome ∧ x.stamp<19320101 then
    x.pre1932DiscoveryOrPercentageRecomputed=some n
  else n≥annualWear x ∧ n≥taxedWear x ∧ (n=annualWear x ∨ n=taxedWear x)) := by
 have k:(if x.stamp<19520101 && !x.old1020Election then x.allowed else x.benefitedExcludingChapter2)=taxedWear x:=by
    simp [taxedWear];grind
 unfold deductibleWear Disposition.requiredWear
 rw [k,show (if x.adoptedMethod then x.allowable else x.straightLine)=annualWear x from rfl]
 cases w:x.pre1932DiscoveryOrPercentageRecomputed <;>simp <;>grind
def reducedExample : Wear:=⟨20250630,false,false,none,true,1200,1600,900,1000,0⟩
end TaxLaw.ReplacementLaw

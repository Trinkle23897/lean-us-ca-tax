import TaxLaw.BasisForKOne
namespace TaxLaw.SubSLaw
open Lean
/-- §1367(b)(4), PL 104-188 §1313(b), RTC §23804. The §1014 basis and the portion
    attributable to income in respect of a decedent are given. -/
structure AtDeath where
 day : California.Date
 inheritedWithin691 : Bool
 basis1014 : Nat
 shareOfValueDueToIRD : Nat
 deriving Repr,FromJson,ToJson
def coversIRD (ca : Bool) (x : AtDeath) :=
 x.inheritedWithin691 && x.day.stamp>(if ca then 19961231 else 19960820)
def onInheritance (ca : Bool) (x : AtDeath) :=
 if x.day.valid && x.shareOfValueDueToIRD≤x.basis1014 then
   some (coversIRD ca x,x.basis1014-(if coversIRD ca x then x.shareOfValueDueToIRD else 0))
 else none
theorem direct_ird (ca : Bool) (x : AtDeath) (v : Bool × Nat) :
 onInheritance ca x=some v ↔ x.day.valid ∧ x.shareOfValueDueToIRD≤x.basis1014 ∧
 (v.1=true ↔ x.inheritedWithin691 ∧ (if ca then 19961231<x.day.stamp else 19960820<x.day.stamp)) ∧
 v.2+(if v.1 then x.shareOfValueDueToIRD else 0)=x.basis1014 := by
 rcases v with ⟨a,b⟩
 cases ca <;>cases a <;>simp [onInheritance,coversIRD] <;>grind
def inherited1997 : AtDeath := ⟨⟨1997,1,1⟩,true,88000,7000⟩
/-- Losses disallowed by basis and by risk are separate. This
    question computes ceilings; it does not claim the risk amount
    as a second release of basis-restricted losses. Use §1041 on
    the entire interest only. -/
structure Deferred where
 heldForBasis : Nat
 heldForRisk : Nat
 allStockTransfer1041 : Bool
 lastSYear : Bool
 stockAtClose : Nat
 increaseThatWouldIncreaseRiskBefore : Nat
 endOfEligibleWindow : Bool
 deriving Repr,ToJson,FromJson
structure AfterYear where
 nextYearForSameOwner : Nat
 nextYearForTransferee : Nat
 asOfWindowEnd : Nat
 stockLeft : Nat
 riskWindowCeiling : Nat
 deriving Repr,DecidableEq,ToJson
def inLaterYear (x : Deferred) :=
 let transfer:=if x.allStockTransfer1041 then x.heldForBasis else 0
 let eligible:=x.lastSYear && x.endOfEligibleWindow
 let release:=if eligible then min x.heldForBasis x.stockAtClose else 0
 AfterYear.mk (if x.lastSYear then 0 else x.heldForBasis-transfer)
  (if x.lastSYear then 0 else transfer) release (x.stockAtClose-release)
  (if eligible then min x.heldForRisk x.increaseThatWouldIncreaseRiskBefore else 0)
theorem after_s_or_next (x : Deferred) (v : AfterYear) :
 some (inLaterYear x)=some v ↔
 v.nextYearForSameOwner+v.nextYearForTransferee=(if x.lastSYear then 0 else x.heldForBasis) ∧
 (if x.allStockTransfer1041 then v.nextYearForSameOwner=0 else v.nextYearForTransferee=0) ∧
 v.asOfWindowEnd+v.stockLeft=x.stockAtClose ∧
 (if x.lastSYear ∧ x.endOfEligibleWindow then
   v.asOfWindowEnd=min x.heldForBasis x.stockAtClose ∧
   v.riskWindowCeiling=min x.heldForRisk x.increaseThatWouldIncreaseRiskBefore
 else v.asOfWindowEnd=0 ∧ v.riskWindowCeiling=0) := by
 cases v
 cases s:x.lastSYear <;>cases k:x.endOfEligibleWindow <;>cases t:x.allStockTransfer1041 <;>
   simp [inLaterYear,s,k,t] <;>omega
def formerS : Deferred := ⟨9000,11000,false,true,8000,2000,true⟩
end TaxLaw.SubSLaw

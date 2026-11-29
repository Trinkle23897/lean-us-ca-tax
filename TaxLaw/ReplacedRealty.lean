import TaxLaw.ElementsInAProperty
namespace TaxLaw.AssetCharacterLaw
open Lean
open California (Date)
structure Taking where
 beforeRules : Nat
 otherwiseRecognized : Nat
 additional1033StockValue : Nat
 valueOrCostOfNew1250 : Nat
 deriving Repr,FromJson,ToJson
def award (q : Taking) :=
 let n:=min q.beforeRules (max (q.otherwiseRecognized+q.additional1033StockValue)
                        (q.beforeRules-q.valueOrCostOfNew1250))
 (n,q.beforeRules-n)
theorem deferred_additional (q : Taking) (v : Nat × Nat) :
 some (award q)=some v ↔
 v.1+v.2=q.beforeRules ∧
 v.2=min q.valueOrCostOfNew1250 (q.beforeRules-(q.otherwiseRecognized+q.additional1033StockValue)) := by
 cases v; simp [award];omega

/-- Applies to both sections apart from their different exchange
    formulas. Returning none prevents §1245 replacement arithmetic
    from leaking into §1250. -/
def otherReal (q : Nat × Markets.Conveyance) : Option Nat :=
 match q.2 with
 | .replaced1031_1033 .. => none
 | t => some (Markets.ordinary1245 q.1 t)
theorem gift_and_exemptions (q : Nat × Markets.Conveyance) (v : Nat) :
 otherReal q=some v ↔ RecaptureLaw q.1 v q.2 ∧
   (∀ c d, q.2 ≠ .replaced1031_1033 c d) := by
 have p : Markets.ordinary1245 q.1 q.2 = v ↔ RecaptureLaw q.1 v q.2 := recover _ _ _
 cases h:q.2 <;>simp_all [otherReal]

structure Holding where
 constructed : Bool
 acquiredOrInService : Date
 ceased : Date
 earlierDefaultProceedingsOrSpecifiedDate : Option Date
 referenceBasis123 : Bool
 periodFromTransferor : Nat
 deriving Repr,FromJson,ToJson
def first (q : Holding) :=
 if q.constructed then {q.acquiredOrInService with day:=1}
 else California.Statute.plusDays 1 q.acquiredOrInService
def last (q : Holding) := q.earlierDefaultProceedingsOrSpecifiedDate.getD q.ceased
def dates (q : Holding) := q.acquiredOrInService.valid && q.ceased.valid && (last q).valid &&
      (first q).stamp ≤ (last q).stamp && (last q).stamp ≤ q.ceased.stamp
def heldFrom (q : Holding) :=
 if dates q then some (first q,last q,if q.referenceBasis123 then q.periodFromTransferor else 0) else none
theorem own_clock (q : Holding) (v : Date × Date × Nat) :
 heldFrom q=some v ↔ dates q ∧ v.1=first q ∧ v.2.1=last q ∧
    (q.referenceBasis123 → v.2.2=q.periodFromTransferor) ∧ (¬q.referenceBasis123 → v.2.2=0) := by
 rcases v with ⟨a,b,c⟩; simp [heldFrom];grind
def defaultDate : Holding := ⟨true,⟨2021,5,19⟩,⟨2025,11,1⟩,some ⟨2025,6,20⟩,false,0⟩
end TaxLaw.AssetCharacterLaw

import TaxLaw.SameCountyPortions
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
inductive Locality where
 | city | specialDistrict | school | communityCollege | other
 deriving DecidableEq,ToJson,FromJson,Repr
structure LocalHearing where
 category : Locality
 inCounty : Bool
 receivesAnnualAdValoremRevenue : Bool
 reasonableTimePlaceNoticeAndParticipation : Bool
 deriving ToJson,FromJson,Repr
def hearing (x : Bool × List LocalHearing) :=
 x.1 && x.2.all (fun k=>k.category==.other || !k.inCounty || !k.receivesAnnualAdValoremRevenue ||
   k.reasonableTimePlaceNoticeAndParticipation)
def consulted (k : LocalHearing) :=
 k.category≠.other → k.inCounty → k.receivesAnnualAdValoremRevenue → k.reasonableTimePlaceNoticeAndParticipation
theorem affected_must_be_heard (x : Bool × List LocalHearing) (v : Bool) :
 some (hearing x)=some v ↔ (v=true ↔ x.1 ∧ ∀ k∈x.2,consulted k) := by
 simp [hearing,consulted];grind

inductive Title where
 | direct | lease61c | purchaseContract | shareInEntity | other
 deriving DecidableEq,ToJson,FromJson,Repr
structure Site where
 originalIndividualOwnersOccupyOnePrincipalUnit : Bool
 reasonableSite : Bool
 titleToLand : Title
 replacementAndOwnedBeforeDisaster : Bool
 deriving ToJson,FromJson,Repr
def coveredSite (s : Site) :=
 s.originalIndividualOwnersOccupyOnePrincipalUnit && s.reasonableSite &&
   s.titleToLand != .shareInEntity && s.titleToLand != .other && !s.replacementAndOwnedBeforeDisaster
theorem count_one_unit (s : Site) (v : Bool) :
 some (coveredSite s)=some v ↔ (v=true ↔ s.originalIndividualOwnersOccupyOnePrincipalUnit ∧
   s.reasonableSite ∧ (s.titleToLand=.direct ∨ s.titleToLand=.lease61c ∨ s.titleToLand=.purchaseContract) ∧
   ¬s.replacementAndOwnedBeforeDisaster) := by
 cases e:s.titleToLand <;>simp [coveredSite,e] <;>grind

-- The later of completion and purchase supplies the valuation date.
-- A single event may use the same date twice.
def completion (x : Date × Date) :=
 if x.1.valid && x.2.valid then some (if x.1.stamp≥x.2.stamp then x.1 else x.2) else none
theorem later_value (q : Date × Date) (v : Date) :
 completion q=some v ↔ q.1.valid ∧ q.2.valid ∧ v.stamp=max q.1.stamp q.2.stamp ∧
   (q.1.stamp≥q.2.stamp → v=q.1) ∧ (q.1.stamp<q.2.stamp → v=q.2) := by
 simp [completion];grind
def refund (q : Bool × Nat × Nat) := if q.1 then q.2.1-q.2.2 else 0
theorem refund_excess_only (q : Bool × Nat × Nat) (v : Nat) :
 some (refund q)=some v ↔ (v>0 ↔ q.1 ∧ q.2.1>q.2.2) ∧
 (v>0 → v+q.2.2=q.2.1) := by simp [refund];grind
end TaxLaw.ReplacementLaw

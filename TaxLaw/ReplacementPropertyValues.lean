import TaxLaw.ReplacementOrdinances
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
open Replacement (Quote Disaster Contamination)
deriving instance ToJson,FromJson,Repr for Contamination
def crossCounty (d : Disaster) :=
 if d.sameCounty then none else (Replacement.rebuild d).toOption
def CrossCountyThreshold (x : Disaster) (v : Quote) :=
 let adjusted:=x.originalAdjustedBaseThroughReplacement
 v.grant=Replacement.otherEligible x ∧ v.statutoryExcessRefund69_3=v.grant ∧
   v.reassessOriginalRetainItsBaseBar70c=v.grant ∧
   (v.grant → 100*x.comparableValue ≤ v.ceilingCents ∧
     v.newBaseCents=100*(adjusted+x.dissimilarValue)) ∧
   (¬v.grant → v.newBaseCents=100*(x.comparableValue+x.dissimilarValue))
theorem different_county (d : Disaster) (v : Quote) :
 crossCounty d=some v ↔ ¬d.sameCounty ∧ Replacement.rebuild d=.ok v ∧ CrossCountyThreshold d v := by
 have same:(Replacement.rebuild d).toOption=some v ↔ Replacement.rebuild d=.ok v:=by
   cases Replacement.rebuild d <;>simp [Except.toOption]
 have consequence:¬d.sameCounty → Replacement.rebuild d=.ok v → CrossCountyThreshold d v:=by
   intro k h
   unfold Replacement.rebuild at h
   split at h <;>cases h
   have less:Replacement.otherEligible d → 100*d.comparableValue≤Replacement.ceilingCents d:=by
     simp only [Replacement.otherEligible,Bool.and_eq_true,decide_eq_true_eq]
     intro a;exact a.1.2
   simp [CrossCountyThreshold,Replacement.estimate,Replacement.sameEligible,k]
   grind
 simp [crossCounty,same];grind

/-- The rate is part of the ceiling, not a property tax rate.
    The eligible initial date, land value, and final purchase or
    construction date must be established separately. -/
def availableYears (caToxic : Bool) : Nat := if caToxic then 5 else 3
def rateOn (caToxic : Bool) (q : Date × Date) :=
 if q.1.valid && q.2.valid && q.1.stamp<q.2.stamp &&
        ISO.within q.1 (availableYears caToxic*12) q.2 &&
        [12,24,36,48].all (fun n=>(ISO.afterMonths q.1 n).valid)
 then some (Replacement.increased q.1 q.2) else none
theorem valuation_step (toxic : Bool) (q : Date × Date) (v : Nat) :
 rateOn toxic q=some v ↔ q.1.valid ∧ q.2.valid ∧ q.1.stamp<q.2.stamp ∧
   ISO.within q.1 (if toxic then 60 else 36) q.2 ∧
   (∀ n∈[12,24,36,48],(ISO.afterMonths q.1 n).valid) ∧
   v=105+5*([12,24,36,48].filter fun n=>!(ISO.within q.1 n q.2)).length := by
 cases toxic <;>simp [rateOn,availableYears,Replacement.increased] <;>grind

def healthData (s : Contamination) :=
 s.transferred.valid && s.acquiredOrCompleted.valid && s.filed.valid &&
 s.receivingResolutionEffectiveOn.all (·.valid) &&
 (ISO.afterMonths s.transferred 60).valid && (ISO.afterMonths s.acquiredOrCompleted 36).valid &&
 s.transferred.stamp<s.acquiredOrCompleted.stamp && s.acquiredOrCompleted.stamp≤s.filed.stamp
def exposed (s : Contamination) : Option (Option (Date × Nat)) :=
 if healthData s then
   some (if Replacement.qualified s then some (s.acquiredOrCompleted,s.originalAdjustedToAcquisition) else none)
 else none
theorem no_competing_relief (s : Contamination) (v : Option (Date × Nat)) :
 exposed s=some v ↔ healthData s ∧
   (v.isSome ↔ Replacement.qualified s) ∧
   (v.isSome → ¬s.participatedOrPresumptionStands ∧ ¬s.received74_7orSigned63_1or63_2 ∧
     (s.sameCounty ∨ ∃ d,s.receivingResolutionEffectiveOn=some d ∧ 19981103≤d.stamp ∧ d.stamp≤s.acquiredOrCompleted.stamp) ∧
     v=some (s.acquiredOrCompleted,s.originalAdjustedToAcquisition)) := by
 have h:Replacement.qualified s → ¬s.participatedOrPresumptionStands ∧ ¬s.received74_7orSigned63_1or63_2 ∧
     (s.sameCounty ∨ ∃ d,s.receivingResolutionEffectiveOn=some d ∧ 19981103≤d.stamp ∧ d.stamp≤s.acquiredOrCompleted.stamp):=by
   cases e:s.receivingResolutionEffectiveOn <;>simp [Replacement.qualified,e] <;>grind
 cases v <;>simp [exposed] <;>grind
def formerSite : Contamination :=
 ⟨⟨2020,9,1⟩,⟨2025,9,1⟩,⟨2025,9,2⟩,true,true,false,true,true,false,some ⟨2025,9,1⟩,true,false,120000,70000,150000⟩
end TaxLaw.ReplacementLaw

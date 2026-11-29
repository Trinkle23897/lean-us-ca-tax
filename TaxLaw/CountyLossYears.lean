import TaxLaw.DisasterOrSuspension
namespace TaxLaw.DamageLaw
open Lean
open Loss
-- Event numbering is internal. Each statute binds to exactly its
-- own family. Historical adjusted income/corporate allocations
-- are verified externally. §17207.4 is evidence, not a disaster.
structure Range where
 corporate : Bool
 firstIndex : Nat
 lastIndex : Nat
 deriving Repr
def eventsAt (s : Range) (e : Event) :=
 ((List.range (s.lastIndex+1)).filter (fun n=>n≥s.firstIndex && qualifies s.corporate e n))
theorem include_each_cause (s : Range) (e : Event) (v : List Nat) :
 some (eventsAt s e)=some v ↔
 v.Pairwise (· < ·) ∧ (∀ n,n∈v ↔ n≥s.firstIndex ∧ n≤s.lastIndex ∧ e.inCalifornia ∧
 e.namedEventRelatednessProclamationsVerified ∧ e.eventDate.valid ∧
 (protectedNOL n ∨ e.governorDisasterArea) ∧ listed s.corporate e n) := by
 have sorted:(eventsAt s e).Pairwise (· < ·):=by
   apply List.Pairwise.filter
   exact List.pairwise_lt_range
 have mem (n : Nat) : n∈eventsAt s e ↔ n≥s.firstIndex ∧ n≤s.lastIndex ∧ e.inCalifornia ∧
   e.namedEventRelatednessProclamationsVerified ∧ e.eventDate.valid ∧
   (protectedNOL n ∨ e.governorDisasterArea) ∧ listed s.corporate e n := by
   simp [eventsAt,qualifies];grind
 simp only [Option.some.injEq,←mem]
 constructor
 · rintro rfl;exact ⟨sorted,fun _=>Iff.rfl⟩
 · rintro ⟨o,m⟩
   have x : (eventsAt s e).Nodup:=sorted.imp Nat.ne_of_lt
   have y : v.Nodup:=o.imp Nat.ne_of_lt
   apply List.Perm.eq_of_pairwise (by intros;omega) sorted o
   rw [List.perm_iff_count]
   intro a
   simp [List.Nodup.count x,List.Nodup.count y,m a]
def chooseOld (s : Range) (x : ReliefCheck) :=
 let d:=x.claim
 if d.company≠s.corporate ∨ ¬d.reviewedAllocationAndIncome ∨
    d.event.eventDate.year≠d.event.yearSustained then none
 else if !(eventsAt s d.event).contains d.item then some none
 else ((inspectRelief x).toOption).map some
def EndBalance (x : ReliefCheck) (v : Relief) :=
 let d:=x.claim
 let ea:=electBack d
 let r:=award d ea
 r.deductionYear<2025 ∧ x.amountsEarlierInOrder.length+r.deductionYear=2024 ∧
 v.electionAllowed=ea ∧ v.original=r ∧
 v.separateBefore2025Use=legacyAvailable r.deductionYear r.separateExcess x.amountsEarlierInOrder
theorem every_year_needed (x : ReliefCheck) (v : Relief) :
 (inspectRelief x).toOption=some v ↔ activated x.claim ∧ EndBalance x v := by
 cases v
 simp only [EndBalance,inspectRelief,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw,
            pure,Except.pure]
 split
 · simp_all [Except.toOption]
 · split <;>simp_all [Except.toOption] <;>grind
theorem section_of_origin (s : Range) (x : ReliefCheck) (v : Option Relief) :
 chooseOld s x=some v ↔
 let d:=x.claim
 d.company=s.corporate ∧ d.event.eventDate.year=d.event.yearSustained ∧ d.reviewedAllocationAndIncome ∧
 (if d.item∈eventsAt s d.event then ∃ t,v=some t ∧ EndBalance x t else v=none) := by
 have e : x.claim.item∈eventsAt s x.claim.event → qualifies s.corporate x.claim.event x.claim.item:=by
   simp [eventsAt]
 by_cases h : x.claim.company=s.corporate ∧ x.claim.event.eventDate.year=x.claim.event.yearSustained ∧
    x.claim.reviewedAllocationAndIncome
 · by_cases a:x.claim.item∈eventsAt s x.claim.event
   · have k:activated x.claim:=by simp [activated,h.1,h.2.1,h.2.2,e a]
     simp [chooseOld,h.1,h.2.1,h.2.2,a, -Option.map_eq_some_iff]
     rw [Option.map_eq_some_iff]
     simp only [every_year_needed,k,true_and]
     grind
   · simp [chooseOld,h.1,h.2.1,h.2.2,a,eq_comm]
 · simp [chooseOld];grind
end TaxLaw.DamageLaw

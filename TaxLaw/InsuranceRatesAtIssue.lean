import TaxLaw.DeathBenefitCorridor
namespace TaxLaw.DefinitionLaw
open Lean
/-- Calendar-year list of changes to the prescribed U.S. valuation
    rate for guarantees longer than 20 years. Contract dates, source
    rates (annual compounding, exact basis points) and completeness
    of this evidence must be independently established. -/
structure RateBook where
 issueYear : Nat
 prescribedChangesEffectiveInYear : List (Nat × Nat)
 monthlyStartYear : Nat
 monthlyMidTermInOrder : List Nat
 completeRelevantDatesAndAmounts : Bool
 deriving Repr,ToJson,FromJson
def relevant (q : RateBook) :=
 q.prescribedChangesEffectiveInYear.filter (fun p => 2021≤p.1 && p.1<q.issueYear)
def lastOf : List (Nat × Nat) → Option (Nat × Nat)
 | [] => none
 | p::xs => match lastOf xs with
      | none => some p
      | some r => some (if p.1≤r.1 then r else p)
theorem most_recent (xs : List (Nat × Nat)) :
 (lastOf xs=none ↔ xs=[]) ∧ ∀ k, lastOf xs=some k → k∈xs ∧ ∀ m∈xs,m.1≤k.1 := by
 induction xs with
 | nil => simp [lastOf]
 | cons p xs ih =>
    cases t:lastOf xs with
    | none => have e:=ih.1.mp t;subst xs;simp [lastOf]
    | some y =>
       obtain ⟨m,a⟩:=ih.2 _ t
       simp only [lastOf,t]
       split <;>simp only [reduceCtorEq,Option.some.injEq,List.mem_cons] <;>grind
def adjustment (q : RateBook) := lastOf (relevant q)
def federalAvg (q : RateBook) :=
 100*((q.monthlyMidTermInOrder.sum+3000)/6000)
def rateFor (q : RateBook) : Option Nat :=
 if q.issueYear<2021 || !q.completeRelevantDatesAndAmounts ||
      !decide ((relevant q).map Prod.fst).Nodup then none else
 match adjustment q with
 | none => some 200
 | some (before,r) =>
     if q.monthlyMidTermInOrder.length==60 && q.monthlyStartYear+7==before+1 then
       some (min r (federalAvg q)) else none
theorem prescribed_and_federal (x : RateBook) (v : Nat) :
 rateFor x=some v ↔ x.issueYear≥2021 ∧ x.completeRelevantDatesAndAmounts ∧
   ((relevant x).map Prod.fst).Nodup ∧
   ((adjustment x=none ∧ v=200) ∨
     ∃ pre r, adjustment x=some (pre,r) ∧ x.monthlyMidTermInOrder.length=60 ∧
       x.monthlyStartYear+7=pre+1 ∧ v=min r (100*((x.monthlyMidTermInOrder.sum+3000)/6000))) := by
 cases a:adjustment x with
 | none => simp [rateFor,a];grind
 | some r => cases r;simp [rateFor,a,federalAvg];grind

structure TwentyPay where
 nondecreasingAnnualRequired : Nat
 sameIssuerEarliestStateFiling : California.Date
 onFileInCorrectState : Bool
 deriving Repr,ToJson,FromJson
def twentyPay (p : TwentyPay) :=
 if !p.sameIssuerEarliestStateFiling.valid then none else
 some (p.nondecreasingAnnualRequired≥20 && p.sameIssuerEarliestStateFiling.stamp<19830928 && p.onFileInCorrectState)
theorem earlier_filing (p : TwentyPay) (v : Bool) :
 twentyPay p=some v ↔ p.sameIssuerEarliestStateFiling.valid ∧
  (v=true ↔ p.nondecreasingAnnualRequired≥20 ∧ p.sameIssuerEarliestStateFiling.stamp≤19830927 ∧ p.onFileInCorrectState) := by
 unfold twentyPay;grind
def newIssue (mean : Nat) : RateBook := ⟨2025,[(2022,350)],2016,List.replicate 60 mean,true⟩
end TaxLaw.DefinitionLaw

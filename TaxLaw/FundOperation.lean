import TaxLaw.TaxReturnGifts
namespace TaxLaw.Checkoff
open SourceReading Procedure Merchants Lean
/-- Specific provisions before other overrides. An external determination
    controls whether the estimate test is required and resolves interaction
    with the minimum in §18873 or a later change. -/
def ordinaryCutoff (f : Fund) (firstAppearance : Nat) : Option Nat :=
 match f with
 | .seniors | .parks => none
 | .officers | .firefighters => some 2028
 | .supplies => some 2029
 | .wildlife | .als => some 2031
 | .dementia | .endangered | .breast | .cancer | .coast | .advocacy => some 2032
 | .food => some 2033
 | .mental | .animals | .pediatric | .parkinson => some (firstAppearance+7)
def articleMinimum (f : Fund) (applicableIndexed : Nat) : Option Nat :=
 match f with
 | .seniors | .advocacy => none
 | .officers | .parks | .supplies => some applicableIndexed
 | .coast => some 200000
 | _ => some 250000
structure FundStatus where
  firstAppearance : Nat
  evaluatedYear : Nat
  testRequiredAndBoardEstimateMade : Bool
  applicableIndexedMinimum : Nat
  projectedContributions : Nat
  specialJanuaryDateDeleted : Bool
  priorOrSpecialRepealYear : Option Nat
  controllingMinimumOverride : Option Nat
def conditionalExpiry (f : Fund) := f == .officers || f == .firefighters
def expectedMinimum (f : Fund) (x : FundStatus) :=
 if x.testRequiredAndBoardEstimateMade && (!conditionalExpiry f || x.specialJanuaryDateDeleted) then
   x.controllingMinimumOverride.orElse (fun _ => articleMinimum f x.applicableIndexedMinimum)
 else none
def fails (f : Fund) (x : FundStatus) :=
  (expectedMinimum f x).any (fun b => x.projectedContributions < b)
def ageCutoff (f : Fund) (x : FundStatus) :=
 x.priorOrSpecialRepealYear.orElse (fun _ =>
   if conditionalExpiry f && x.specialJanuaryDateDeleted then none else ordinaryCutoff f x.firstAppearance)
def excludedYear (f : Fund) (x : FundStatus) :=
 fails f x || (ageCutoff f x).any (fun endYear => x.evaluatedYear≥endYear)
theorem actual_equal (f : Fund) (x : FundStatus) (h : expectedMinimum f x = some x.projectedContributions) :
 fails f x = false := by simp [fails,h]
theorem fixed_first (f : Fund) (x : FundStatus) (h : conditionalExpiry f)
  (u : x.specialJanuaryDateDeleted = false) : fails f x = false := by
  simp [fails,expectedMinimum,h,u]
def window (f : Fund) := onFacts (fun q : FundStatus =>
  (expectedMinimum f q,ageCutoff f q,excludedYear f q))
def defaultMinimum (y first : Nat) : Option Nat := if y ≥ first+2 then some 250000 else none
def newFund : Article "CA:18873" :=
  ⟨direct (fun x : Date × Nat × Nat × Option Nat => !TaxableYear.earlier x.1 ⟨2017,1,2⟩)
    (fun (_effectiveOfNewOrExtended,first,current,specifiedCutoff) =>
       (specifiedCutoff.getD (first+7),defaultMinimum current first))⟩
def oldFund : Article "CA:18874" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.1 && !x.2.1)
    (fun (_on2016FormWithMinimum,_unconditionalRepeal,wouldApply2017) => (0,max 250000 wouldApply2017))⟩
def promoteFunds : Article "CA:18872" :=
  ⟨onFacts (fun _ : Unit => "Legislative finding on importance of public awareness of return contributions.")⟩
def expires401 : Article "CA:18766" :=
  ⟨window .dementia⟩
def expires403 : Article "CA:18744" :=
  ⟨window .endangered⟩
def expires405 : Article "CA:18796" :=
  ⟨window .breast⟩
def expires406 : Article "CA:18804" :=
  ⟨window .firefighters⟩
def expires407 : Article "CA:18855" :=
  ⟨window .food⟩
def expires408 : Article "CA:18808" :=
  ⟨window .officers⟩
def expires413 : Article "CA:18864" :=
  ⟨window .cancer⟩
def expires422 : Article "CA:18898" :=
  ⟨window .supplies⟩
def expires423 : Article "CA:18900.4" :=
  ⟨window .parks⟩
def expires424 : Article "CA:18748" :=
  ⟨window .coast⟩
def expires431 : Article "CA:18901.9.3" :=
  ⟨window .animals⟩
def expires438 : Article "CA:18733" :=
  ⟨window .advocacy⟩
def expires439 : Article "CA:18749.3" :=
  ⟨window .wildlife⟩
def expires445 : Article "CA:18857.3" :=
  ⟨window .mental⟩
def expires447 : Article "CA:18885" :=
  ⟨window .als⟩
def expires448 : Article "CA:18723" :=
  ⟨window .pediatric⟩
def expires449 : Article "CA:18703" :=
  ⟨window .parkinson⟩
end TaxLaw.Checkoff

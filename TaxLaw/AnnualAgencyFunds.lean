import TaxLaw.QualifiedPlan
namespace TaxLaw.FinancingLaw
open Lean
-- An indexed ceiling and set-asides for the common annual
-- California pool, counted once across the three parts.
structure PoolCA where
 calendarYear : Nat
 urbanCPI2001 : Nat
 precedingFinalUrbanCPI : Nat
 additionalAppropriation : Nat
 agencyAlignmentCompleted : Bool
 stillUnusedPriorYears : Nat
 returnedBecauseUntimelyOrByMutualCancellation : Nat
 unallocatedOrReturnedFromFormerFarmworkerCredits : Nat
 legislatedFarmworkerAfter2034? : Option Nat
 allFourYearsOfAwardsThisYear : Nat
 deriving Repr,ToJson,FromJson
def fullSupplement (q : PoolCA) :=
 if q.calendarYear<2020 then 0
 else if q.calendarYear=2020 then 500000000
 else if q.agencyAlignmentCompleted then min 500000000 q.additionalAppropriation else 0
def ordinaryPool (q : PoolCA) :=
 let c:=if q.calendarYear=2001 then q.urbanCPI2001 else max q.urbanCPI2001 q.precedingFinalUrbanCPI
 70000000*c
def standaloneFarm (q : PoolCA) := 500000+q.unallocatedOrReturnedFromFormerFarmworkerCredits
def aggregateIndexed (q : PoolCA) :=
 ordinaryPool q+q.urbanCPI2001*(fullSupplement q+q.stillUnusedPriorYears+
 q.returnedBecauseUntimelyOrByMutualCancellation+standaloneFarm q)
def additionalFarm20 (q : PoolCA) : Option Nat :=
 if q.calendarYear<2024 then some 0 else
 if q.calendarYear<2035 then some (min 500000000 (fullSupplement q))
 else (q.legislatedFarmworkerAfter2034?.filter (· ≤fullSupplement q)).map (· * 20)
structure BudgetTotals where
 totalUSD : Fraction
 withinCombinedCeiling : Bool
 separateFarmworker : Nat
 insideSupplementFarmworkerInTwentieths : Nat
 mixedProgramUpperBound : Nat
 deriving DecidableEq,Repr,ToJson
def funding (q : PoolCA) : Option BudgetTotals :=
 if q.calendarYear<2001 || q.urbanCPI2001=0 || q.precedingFinalUrbanCPI=0 then none else
 (additionalFarm20 q).map fun f=>
 ⟨(aggregateIndexed q,q.urbanCPI2001),decide (q.allFourYearsOfAwardsThisYear*q.urbanCPI2001≤aggregateIndexed q),
   standaloneFarm q,f,min 200000000 (fullSupplement q)⟩
theorem common_ceiling (q : PoolCA) (v : BudgetTotals) :
 funding q=some v ↔
 q.calendarYear≥2001 ∧ 0<q.urbanCPI2001 ∧ 0<q.precedingFinalUrbanCPI ∧
 v.totalUSD=(aggregateIndexed q,q.urbanCPI2001) ∧
 (v.withinCombinedCeiling ↔ v.totalUSD.1≥q.allFourYearsOfAwardsThisYear*v.totalUSD.2) ∧
 v.separateFarmworker=standaloneFarm q ∧
 additionalFarm20 q=some v.insideSupplementFarmworkerInTwentieths ∧
 v.mixedProgramUpperBound=min (fullSupplement q) 200000000 := by
 rcases v with ⟨a,b,c,d,e⟩;cases k:additionalFarm20 q <;>
   simp [funding,k,ExclusionLaw.sameAnswer b,Nat.min_comm] <;>grind
theorem reserve_without_double_count (q : PoolCA) (v : Nat) :
 additionalFarm20 q=some v ↔
 (q.calendarYear<2024 ∧ v=0) ∨
 (q.calendarYear≥2024 ∧ q.calendarYear≤2034 ∧ v=min (20*25000000) (fullSupplement q)) ∨
 (q.calendarYear≥2035 ∧ ∃ f, q.legislatedFarmworkerAfter2034?=some f ∧ f≤fullSupplement q ∧ v=20*f) := by
 cases h:q.legislatedFarmworkerAfter2034? <;> simp [additionalFarm20,h,Option.filter] <;>grind
def testPool (year : Nat) : PoolCA :=
 ⟨year,100,145,500000000,true,100000,100000,0,none,602200000⟩
structure LastRound where
 aboutToHoldFinal : Bool
 justConcludedFinal : Bool
 unallocatedAtApplicableDecision : Nat
 forRequiredH2AHousing : Bool
 deriving Repr,ToJson,FromJson
def farmRelease (early : Bool) (x : LastRound) :=
 (!early && x.forRequiredH2AHousing,
  if (if early then x.aboutToHoldFinal else x.justConcludedFinal) then x.unallocatedAtApplicableDecision else 0)
theorem change_at_final_round (early : Bool) (x : LastRound) (v : Bool × Nat) :
 some (farmRelease early x)=some v ↔
 (v.1 ↔ ¬early ∧ x.forRequiredH2AHousing) ∧
 (if (early ∧ x.aboutToHoldFinal) ∨ (¬early ∧ x.justConcludedFinal) then
    v.2=x.unallocatedAtApplicableDecision else v.2=0) := by
 cases v;cases early <;> simp [farmRelease] <;>grind
structure Rural where
 availableAnnualTotal : Nat
 reserved : Nat
 remaining : Nat
 onOrAfterOctober31 : Bool
 eligibleRuralApplicationsPendingAtOctober31 : Bool
 deriving Repr,ToJson,FromJson
def ruralRound (x : Rural) :=
 (decide (5*x.reserved≥x.availableAnnualTotal),
  if x.onOrAfterOctober31 && !x.eligibleRuralApplicationsPendingAtOctober31 then x.remaining else 0)
theorem rural_pending_application (x : Rural) (v : Bool × Nat) :
 some (ruralRound x)=some v ↔ (v.1 ↔ x.reserved≥(x.availableAnnualTotal+4)/5) ∧
 (if x.eligibleRuralApplicationsPendingAtOctober31 ∨ ¬x.onOrAfterOctober31 then v.2=0 else v.2=x.remaining) := by
 rcases v with ⟨a,b⟩;simp [ruralRound,ExclusionLaw.sameAnswer a];grind
end TaxLaw.FinancingLaw

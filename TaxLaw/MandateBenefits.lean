import TaxLaw.CoverageGaps
namespace TaxLaw.Mandated
open SourceReading Procedure Merchants Lean
open California.Admin
structure Spent where
  incomeIncludedWhenDependentRequiredToFile : Option Int
  monthsFromPriorYearAtJanuary : Nat
  firstAdultMonthOr13 : Nat
  facts : List Month
  deriving Repr,ToJson,FromJson
def ages (x : Personal.Input) :=
  let h := x.base.household
  [h.head.age] ++ (h.spouse.map (·.age)).toList ++ h.dependents.map (·.age)
structure Coverage where
  beforeOtherCharges : Personal.Input
  ownOrJointGrossForChart : Nat
  nonConstitutionallyExemptInterestAnd911AddBack : Nat
  salaryReductionExcludedFromIncome : Nat
  membersHeadSpouseThenDependents : List Spent
  allOtherExemptionsOwnershipAndGapsIncludingYearBoundariesResolved : Bool
  deriving Repr,ToJson,FromJson
def householdIncome (agi : Int) (x : Coverage) :=
  let dependents := (x.membersHeadSpouseThenDependents.filterMap (·.incomeIncludedWhenDependentRequiredToFile)).sum
  agi + x.nonConstitutionallyExemptInterestAnd911AddBack + dependents
def familyIncome : Article "CA:61000" :=
  ⟨onFacts (fun q : Int × Coverage => householdIncome q.1 q.2)⟩
def liability : Article "CA:61010" :=
  ⟨direct (fun x : Bool × Bool × Bool => x.1)
    (fun (_liableAfterExemptions,dependent,joint) =>
      (if dependent then "Person claiming dependent" else "Responsible individual",joint))⟩
def penalty : Article "CA:61015" :=
  ⟨onFacts (fun q : Nat × Nat × List Uncovered × Nat =>
    let (income,grossLimit,entries,qualifyingFederalReduction) := q
    (mandatePenalty income grossLimit entries).map (· - qualifyingFederalReduction))⟩
-- Federal flat rate and percentage both zero for 2025.
def federal2025 (membersNumerator excessIncome bronze : Nat) :=
  min bronze (max (min (0 * membersNumerator) (3*0)) (0 * excessIncome))
def nationwide : Article "US:5000A" :=
  ⟨onFacts (fun q : Nat × Nat × Nat => federal2025 q.1 q.2.1 q.2.2)⟩
theorem zero_federal (people income bronze : Nat) : federal2025 people income bronze = 0 := by simp [federal2025]
theorem capped_net (income threshold paid fee : Nat) (u : List Uncovered)
    (h : mandatePenalty income threshold u = some fee) : fee - paid ≤ bronzeCap u := by
  exact Nat.le_trans (Nat.sub_le fee paid) (premium_caps _ _ _ _ h)
structure PersonalGap where
  firstGapMonthsExempted : Option (Nat × Nat)
  penaltyMonths : List Nat
  firstAdult : Nat
  deriving Repr,DecidableEq,ToJson
def fit (age : Nat) (s : Spent) :=
  s.facts.length==12 && 0<s.firstAdultMonthOr13 && s.firstAdultMonthOr13≤13 &&
  (age==18 || s.firstAdultMonthOr13==(if age<18 then 13 else 1))
def gaps (a : Nat) (s : Spent) : PersonalGap :=
  let g := s.facts.map (failure a)
  let span := firstGap s.monthsFromPriorYearAtJanuary g
  ⟨span.map (fun t => (t.fromZero+1,t.untilZero)),((List.range 12).filter (penalized g span)).map (·+1),
    s.firstAdultMonthOr13⟩
def sumUp (g : List PersonalGap) (month : Nat) : Uncovered :=
  let candidates := g.filter (fun p => p.penaltyMonths.contains month)
  let n := (candidates.filter (fun p => decide (p.firstAdult≤month))).length
  ⟨n,candidates.length-n⟩
def monthStates (g : List PersonalGap) := (List.range 12).map (fun j => sumUp g (j+1))
theorem every_month (g : List PersonalGap) : (monthStates g).length = 12 := by simp [monthStates]
end TaxLaw.Mandated

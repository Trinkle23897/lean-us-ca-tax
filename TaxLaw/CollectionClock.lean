import TaxLaw.RefundSuits
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
structure Stay where
  firstApplicable : Date
  lastInclusiveWithStatutoryTail : Date
  deriving Repr,ToJson,FromJson
structure Count where
  throughExclusive : Nat
  suspended : Nat
  deriving Repr,DecidableEq
def extend (baseEnd : Nat) (acc : Count) (r : Stay) :=
  let a := civilDay r.firstApplicable
  let b := civilDay r.lastInclusiveWithStatutoryTail+1
  if a > baseEnd+acc.suspended then acc else
  Count.mk (max acc.throughExclusive b) (acc.suspended+(b-max a acc.throughExclusive))
theorem no_repeat (e : Nat) (c : Count) (r : Stay) :
    extend e (extend e c r) r = extend e c r := by
  unfold extend
  grind
theorem complete_overlap (e : Nat) (c : Count) (r : Stay)
    (prior : civilDay r.lastInclusiveWithStatutoryTail < c.throughExclusive) :
    extend e c r = c := by cases c; simp [extend] at *; omega
def taxBankruptcy (collection : Bool) (first last : Date) : Stay :=
   ⟨first,if collection then months last 6 else California.Statute.plusDays 60 last⟩
def bankruptcyToll : Article "US:6503" :=
  ⟨direct (fun title11Prohibition : Bool × Bool × Date × Date => title11Prohibition.1)
    (fun (_,collect,first,last) => taxBankruptcy collect first last)⟩
def ordered : List Stay → Bool
  | [] | [_] => true
  | h::k::ks => h.firstApplicable.stamp ≤ k.firstApplicable.stamp && ordered (k::ks)
structure Liability where
  subjectToSameYearOrdinaryTax : Bool
  irsTimelyAssessment : List Date
  ftbDueAndPayableExcept19777_5 : List Date
  irsAdjudicatedStays : List Stay
  ftbAdjudicatedStays : List Stay
  noCivilOrProbateActionOverridesOnlyStaysApplicableToAll : Bool
  deriving Repr,ToJson,FromJson
structure Clock where
  began : Date
  beforeSuspensions : Date
  extraCalendarDays : Nat
  adjustedNominal : Date
  deriving Repr,DecidableEq,ToJson
def clock (us : Bool) (start : Date) (stays : List Stay) :=
  let original := months start (if us then 120 else 240)
  let acc := stays.foldl (extend (civilDay original)) ⟨civilDay start,0⟩
  Clock.mk start original acc.suspended (California.Statute.plusDays acc.suspended original)
def collectionRule : Article "US:6502" :=
  ⟨direct (fun d : Liability => d.subjectToSameYearOrdinaryTax &&
     d.noCivilOrProbateActionOverridesOnlyStaysApplicableToAll && ordered d.irsAdjudicatedStays)
     (fun q => q.irsTimelyAssessment.map (fun t => clock true t q.irsAdjudicatedStays))⟩
theorem no_after (e : Nat) (c : Count) (r : Stay) (late : civilDay r.firstApplicable > e+c.suspended) :
     extend e c r = c := by simp [extend,late]
structure RecoveryClocks where
  federalAssessments : List Clock
  californiaTaxYear : Clock
  deriving Repr,DecidableEq,ToJson
def acceptable (xs : List Stay) :=
  ordered xs && xs.all (fun q => q.firstApplicable.valid && q.lastInclusiveWithStatutoryTail.valid &&
     q.firstApplicable.stamp ≤ q.lastInclusiveWithStatutoryTail.stamp && q.lastInclusiveWithStatutoryTail.year ≤ 2100)
def recoverClocks (q : Liability) : Except String RecoveryClocks := do
  let first :: rest := q.ftbDueAndPayableExcept19777_5 | throw "Provide CA due and payable dates."
  let dates := q.irsTimelyAssessment++q.ftbDueAndPayableExcept19777_5
  if q.irsTimelyAssessment.isEmpty || !dates.all (fun d => d.valid && d.year ≥ 2025 && d.year < 2100) ||
    !q.subjectToSameYearOrdinaryTax || !q.noCivilOrProbateActionOverridesOnlyStaysApplicableToAll ||
    !acceptable q.irsAdjudicatedStays || !acceptable q.ftbAdjudicatedStays then
    throw "Verify separate trigger dates, waiver and judgment exclusions, holiday rules, and stays in order with all legal tail periods."
  return ⟨q.irsTimelyAssessment.map (fun d => clock true d q.irsAdjudicatedStays),
           clock false (rest.foldl laterDate first) q.ftbAdjudicatedStays⟩
def owed (overlap : Bool) : Liability :=
  let spans : List Stay := [⟨⟨2030,1,1⟩,⟨2030,1,15⟩⟩,⟨⟨2030,1,if overlap then 10 else 16⟩,⟨2030,1,if overlap then 25 else 31⟩⟩]
  ⟨true,[⟨2026,10,23⟩,⟨2028,5,17⟩],[⟨2026,11,2⟩,⟨2028,7,11⟩],spans,[],true⟩
end TaxLaw.Remedy

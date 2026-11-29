import TaxLaw.ChildCredit

namespace TaxLaw.PersonalCredit
open Lean TaxCode.Individual SourceReading

inductive SchoolChoice where | decline | aotc | llc
  deriving DecidableEq, Repr, ToJson, FromJson

structure Fees where
  forLearningPeriodStarting : California.Date
  qualifiedTuitionRequiredFees : Nat
  courseMaterialsForAOTCOnly : Nat
  exemptAidRefundsAndOtherUses : Nat
  paidThisYear : Bool
  deriving Repr, ToJson, FromJson

def current (f : Fees) :=
  let d := f.forLearningPeriodStarting
  f.paidThisYear && d.valid && d.stamp ≥ 20250101 && d.stamp ≤ 20260331

def netFees (f : Fees) (materials : Bool) :=
  if current f then
    f.qualifiedTuitionRequiredFees + (if materials then f.courseMaterialsForAOTCOnly else 0) -
      f.exemptAidRefundsAndOtherUses else 0

structure Student where
  key : Nat
  election : SchoolChoice
  eligibleSchoolAndClaimant : Bool
  timelyIdsAnd1098TOrException : Bool
  eligibleHalfTimeDegreeInAtLeastOnePeriod : Bool
  completedFirstFourAtStart : Bool
  priorAOTCOrHopeYears : Nat
  felonyDrugsAtYearEnd : Bool
  coursesEligibleForLLC : Bool
  items : List Fees
  deriving Repr, ToJson, FromJson

def aotcOK (s : Student) :=
  s.eligibleSchoolAndClaimant && s.timelyIdsAnd1098TOrException &&
    s.eligibleHalfTimeDegreeInAtLeastOnePeriod && !s.completedFirstFourAtStart &&
    s.priorAOTCOrHopeYears < 4 && !s.felonyDrugsAtYearEnd

-- No silent conversion to LLC after an ineligible AOTC election.
def studentsCost (denied : Bool) (s : Student) : Nat × Nat :=
  let pool := fun materials => (s.items.map (netFees · materials)).sum
  match s.election with
  | .aotc => if !denied && aotcOK s then (pool true,0) else (0,0)
  | .llc => if s.eligibleSchoolAndClaimant && s.timelyIdsAnd1098TOrException && s.coursesEligibleForLLC
    then (0,pool false) else (0,0)
  | .decline => (0,0)

theorem one_education_credit (s : Student) (b : Bool) :
    (studentsCost b s).1 = 0 ∨ (studentsCost b s).2 = 0 := by
  unfold studentsCost; cases s.election <;> dsimp <;> grind

structure Credits8863 where
  filing : Filing
  modified : Int
  eligibleClaimantResidentOrElectedAndNotClaimed : Bool
  barredRefundable : Bool
  historyAOTC : Denied
  students : List Student

def prepareFees (q : Credits8863) :=
  let parts := q.students.map (studentsCost (disallowed 2025 q.historyAOTC))
  (parts.map (fun p => (p.1:Int)),(parts.map Prod.snd).sum)
def college (q : Credits8863) : Option D.EduResult :=
  let ids := q.students.map Student.key
  if !q.eligibleClaimantResidentOrElectedAndNotClaimed || ids.eraseDups.length != ids.length then none
  else
    let p := prepareFees q
    some (D.education2025 q.filing q.modified p.1 p.2 q.barredRefundable)
def education : Article "US:25A" := ⟨direct (fun _ => true) college⟩

structure SchoolFile where
  students : List Student
  verifiedSingleResidentAge35OwnEducationTimelyIds : Bool
  income : Nat
  history : Denied
  deriving Repr, ToJson, FromJson
structure CollegeReturn where
  aotcExpenses : List Int
  llcExpense : Nat
  refundableAOTC : Int
  owner : Personal.Output
  deriving Repr, ToJson

def school (s : SchoolFile) : Except String CollegeReturn := do
  if s.students.length != 1 || s.students.any (fun p => p.items.any
      fun f => !f.forLearningPeriodStarting.valid ||
        f.exemptAidRefundsAndOtherUses > f.qualifiedTuitionRequiredFees+f.courseMaterialsForAOTCOnly) then
    throw "Only one independent eligible student and valid period dates. Verify income and allocation of aid."
  let facts : Credits8863 := ⟨.single,s.income,s.verifiedSingleResidentAge35OwnEducationTimelyIds,
    false,s.history,s.students⟩
  let some a := college facts | throw "Review student, election or taxpayer"
  let p := prepareFees facts
  let h : Household := {filing := .single,head := ⟨35,false⟩,wages := s.income,qualifiedTuition := p.1}
  let r ← Personal.calculate {
    base := {California.Examples.owner with household := h},
    credits := {lifeLearningExpenses := p.2}}
  return ⟨p.1,p.2,a.aotcRefundable,r⟩

def educationFile (d : California.Date) : SchoolFile :=
  let student : Student := ⟨1,.aotc,true,true,true,false,3,false,true,[⟨d,3200,800,0,true⟩]⟩
  ⟨[student],true,50000,⟨none,none,false,false⟩⟩

set_option maxRecDepth 100000 in
theorem prepayment_window :
    (school (educationFile ⟨2026,3,31⟩)).toOption.map (·.owner.federal.line.aotc) = some 2500 ∧
    (school (educationFile ⟨2026,4,1⟩)).toOption.map (·.owner.federal.line.aotc) = some 0 := by decide +kernel

-- Separate contributions for each spouse. Distributions within
-- the testing period can reduce BOTH columns of a joint return.
structure Saving where
  age : Nat
  dependent : Bool
  fullTimeStudent : Bool
  qualifyingDeferralsIRAOwnABLEAndVoluntary : Nat
structure Distribution where
  day : California.Date
  toSpouse : Bool
  distributionYearJoint : Bool
  countedAfterRolloversAndExceptions : Nat
structure SavingYear where
  f : Filing
  magi : Int
  first : Saving
  spouse : Option Saving
  beforeDueExtended : California.Date
  payments : List Distribution

def adjustment8880 (q : SavingYear) (spouse : Bool) :=
  ((q.payments.filter fun x => x.day.stamp ≥ 20230101 && x.day.stamp < q.beforeDueExtended.stamp &&
    (x.toSpouse == spouse || (q.f == .mfj && x.distributionYearJoint))).map
    Distribution.countedAfterRolloversAndExceptions).sum

def saver (q : SavingYear) :=
  let column := fun (s : Saving) (spouse : Bool) =>
    if D.saverEligible s.age s.dependent s.fullTimeStudent then
      [(Int.ofNat s.qualifyingDeferralsIRAOwnABLEAndVoluntary,Int.ofNat (adjustment8880 q spouse))] else []
  Personal.saver8880 q.f q.magi (column q.first false ++ (q.spouse.map (column · true)).getD [])

def retirement : Article "US:25B" :=
  ⟨direct (fun x : SavingYear => (x.f == .mfj) == x.spouse.isSome) saver⟩

theorem single_column (f : Filing) (m c d : Int) :
    Personal.saver8880 f m [(c,d)] = D.saverPerson f m c d := by simp [Personal.saver8880,D.saverPerson]

def oddSaving : Personal.Input :=
  let h : Household := {filing := .mfj,head := ⟨35,false⟩,spouse := some ⟨35,false⟩,
                        wages := 46000,wagesSpouse := 23000,retirementContributions := 2002}
  {base := {California.Examples.owner with household := h},credits := {spouseSavings := 1001}}

set_option maxRecDepth 100000 in
theorem round_after_sum :
    D.saverCredit .mfj 46000 [(1001,0),(1001,0)] = 1002 ∧
    (Personal.calculate oddSaving).toOption.map (·.federal.line.saver) = some 1001 := by decide +kernel

end TaxLaw.PersonalCredit

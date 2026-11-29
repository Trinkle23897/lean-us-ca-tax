import TaxLaw.CustodyPriority
import TaxLaw.EducationCredits
namespace TaxLaw.ParentLaw
open Lean
open PersonalCredit TaxCode.Individual
-- ID test only. Unmarried full-year filer, an education credit for
-- self, or for someone other than filer or spouse. Names and IDs
-- are on the return. Kind after verification, no personal numbers.
inductive Dating where
  | employmentSSNBeforeDue | tinByDue | tinAfterDue | missing
  deriving Repr,DecidableEq,ToJson,FromJson
structure AcademicYear where
  start : California.Date
  aotc : Bool
  taxpayer : Dating
  otherStudent : Option Dating
  allInstitutionEINs : Bool
  deriving Repr,ToJson,FromJson
def academicTin (amended aotc : Bool) (n : Dating) :=
  if amended then n == .employmentSSNBeforeDue else n != .missing && (!aotc || n != .tinAfterDue)
def schoolId (amended : Bool) (x : AcademicYear) : Option Bool :=
  if !inForce amended x.start then none else
  some ((!x.aotc || x.allInstitutionEINs) &&
    academicTin amended x.aotc x.taxpayer && x.otherStudent.all (academicTin amended x.aotc))
def educationNumbers (a : Bool) (x : AcademicYear) :=
  (x.aotc → x.allInstitutionEINs) ∧ ∀ t ∈ x.taxpayer::x.otherStudent.toList,
    if a then t = .employmentSSNBeforeDue else t ≠ .missing ∧ (x.aotc → t ≠ .tinAfterDue)
theorem academic_identification (a : Bool) (x : AcademicYear) (v : Bool) :
    schoolId a x = some v ↔ years a ⟨x.start,.single,0⟩ ∧ (v = true ↔ educationNumbers a x) := by
  have c := first_year a ⟨x.start,.single,0⟩
  have e : ((!x.aotc || x.allInstitutionEINs) &&
    academicTin a x.aotc x.taxpayer && x.otherStudent.all (academicTin a x.aotc)) = true ↔ educationNumbers a x := by
     cases k : x.otherStudent <;> cases a <;>
       simp [academicTin,educationNumbers,k] <;> grind
  simp only [schoolId];grind

structure CourseExpenses where
   student : Student
   disallowedAOTC : Bool
   deriving Repr,ToJson,FromJson
def qualifiedCosts (b : Bool) (s : Student) :=
  (s.items.map (fun z => if z.forLearningPeriodStarting.valid ∧ z.paidThisYear ∧
       20250101 ≤ z.forLearningPeriodStarting.stamp ∧ z.forLearningPeriodStarting.stamp < 20260401 then
      z.qualifiedTuitionRequiredFees + (if b then z.courseMaterialsForAOTCOnly else 0) -
        z.exemptAidRefundsAndOtherUses else 0)).sum
def expenseElection (x : CourseExpenses) := studentsCost x.disallowedAOTC x.student
def LearningExpense (x : CourseExpenses) (p : Nat × Nat) : Prop :=
  let s := x.student
  p.1 = (if s.election = .aotc ∧ s.eligibleSchoolAndClaimant ∧ s.timelyIdsAnd1098TOrException ∧
            s.eligibleHalfTimeDegreeInAtLeastOnePeriod ∧ ¬s.completedFirstFourAtStart ∧
            s.priorAOTCOrHopeYears < 4 ∧ ¬s.felonyDrugsAtYearEnd ∧ ¬x.disallowedAOTC then
           qualifiedCosts true s else 0) ∧
  p.2 = (if s.election = .llc ∧ s.eligibleSchoolAndClaimant ∧ s.timelyIdsAnd1098TOrException ∧
            s.coursesEligibleForLLC then qualifiedCosts false s else 0) ∧ (p.1 = 0 ∨ p.2 = 0)
theorem credit_election (x : CourseExpenses) (v : Nat × Nat) :
  some (expenseElection x) = some v ↔ LearningExpense x v := by
  have q (b : Bool) : qualifiedCosts b x.student = (x.student.items.map (netFees · b)).sum := by
    unfold qualifiedCosts
    congr 2
    funext f
    have h : f.forLearningPeriodStarting.valid →
      (f.forLearningPeriodStarting.stamp < 20260401 ↔ f.forLearningPeriodStarting.stamp ≤ 20260331) := by
      simp [California.Date.valid,California.Date.stamp]
      grind
    simp [netFees,current];grind
  obtain ⟨l,m⟩ := v
  cases t : x.student.election <;>
    simp [expenseElection,LearningExpense,studentsCost,aotcOK,t,q] <;> grind
def academic (a : Bool) : AcademicYear := ⟨(window a).begins,true,.tinByDue,none,true⟩
def semester (month day : Nat) : CourseExpenses := 
  ⟨⟨1,.aotc,true,true,true,false,3,false,true,[⟨⟨2026,month,day⟩,3400,800,200,true⟩]⟩,false⟩
end TaxLaw.ParentLaw

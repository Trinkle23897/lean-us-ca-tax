import TaxLaw.ClassroomLimits
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions Personal TaxCode.Individual
structure Jobs where
  original : Input
  person : Instructor
  spouse : Option Instructor
  previouslyUnusedNetCAExpenses162 : Nat
  unreimbursedStateExpensesAndTaxFreeBenefitsChecked : Bool
  deriving Repr,ToJson,FromJson
def teacherForms (q : Jobs) : Educator.Pair :=
  ⟨educator q.person,q.spouse.map educator⟩
def forEducation (q : Jobs) :=
  {post q.original 0 0 0 q.previouslyUnusedNetCAExpenses162 with educators := some (teacherForms q)}
def bothCosts (q : Jobs) :=
  allInstruction q.person + (q.spouse.map allInstruction).getD 0

theorem two_separate_ceilings (q : Jobs) :
    Educator.amount (teacherForms q) =
      aboveTeacher q.person false + (q.spouse.map (fun s => aboveTeacher s false)).getD 0 ∧
    Educator.amount (teacherForms q) ≤ 600 ∧ Educator.amount (teacherForms q) ≤ bothCosts q := by
  have cap (s : Instructor) : Educator.allowed (educator s) ≤ allInstruction s := by
    have t := (Educator.per_person (educator s)).2.1
    simp only [educator,allInstruction] at *
    omega
  cases st : q.spouse <;>
    simp [Educator.amount,teacherForms,bothCosts,st,(split_classroom _).1]
  all_goals grind [Educator.per_person]

structure SchoolYear where
  netAll : Nat
  aboveLineUS : Nat
  aggregateStateMiscAfterFloor : Int
  tax : Output
  deriving Repr,ToJson

def teacherTaxes (q : Jobs) : Except String SchoolYear := do
  if !verifiableInput q.original || q.original.educators.isSome ||
      q.original.base.household.educatorExpenses != 0 ||
      !q.unreimbursedStateExpensesAndTaxFreeBenefitsChecked ||
      q.previouslyUnusedNetCAExpenses162 > bothCosts q then
    throw "Confirm adjusted eligible expenses, reimbursements and amounts not already included."
  let x := forEducation q
  let t ← Personal.calculate x
  return ⟨bothCosts q,Educator.amount (teacherForms q),afterFloor x t,t⟩

def faculty (hours costs : Nat) : Instructor :=
  ⟨.teacherInstructorCounselorPrincipalAide,.stateRecognizedK12,hours,0,costs,0,0⟩
def twoTeachers (hours : Nat) : Jobs :=
  let h := {California.Examples.worker with filing := .mfj,spouse := some {age:=36},wagesSpouse:=50000}
  ⟨{Cases.baseline with base := {Cases.baseline.base with household := h}},
   faculty 900 480,some (faculty hours 120),600,true⟩
def payingTeacher (received : Nat) : Jobs :=
  let h := {California.Examples.worker with wages := 78000}
  ⟨{Cases.baseline with base := {Cases.baseline.base with household := h}},
     {faculty 900 9500 with taxFreeOrReimbursed := received},none,9500-received,true⟩
end TaxLaw.OrdinaryBase

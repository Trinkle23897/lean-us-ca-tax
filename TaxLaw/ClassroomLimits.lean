import TaxLaw.ItemizedLimits
namespace TaxLaw.OrdinaryBase
open Lean
open Lists Definitions
deriving instance Repr,ToJson,FromJson for Activity,Facility,Instructor
-- Ratio for the calendar year above the relevant 2014 index,
-- measured as an increment in basis points. Halfway rounds up.
def inflationLimit (year increaseBP : Nat) :=
  if year ≤ 2015 then 250 else 250 + 50*((250*increaseBP+250000)/500000)
theorem classroom_index (bp : Nat) :
    Lists.read (.quantity .product) [58,59] (Lists.pair 58 59 250 bp) =
       .resolved (.amount ⟨250*(bp:Int),1⟩) ∧
    (inflationLimit 2025 bp = 300 ↔ 1000 ≤ bp ∧ bp < 3000) := by
  simp [inflationLimit,Lists.read,select,amount,Lists.pair,Values.positions,Operator.arityOk]
  omega
theorem certified_facility (n : Nat) (p : Bool) :
    Lists.read (.logic .allOf) [53,54] (evidenceFor [(53,n > 2),(54,p)]) =
      .resolved (.test (.condition (eligibleFacility 2026 (.earlyChildhood n p)))) ∧
    eligibleFacility 2025 (.earlyChildhood n p) = false := by
  evaluate_group
  simp [eligibleFacility]

-- Club/PE expenses outside the 62(a)(2)(D) categories are not
-- counted above the line. Other qualified instructional activities
-- and interscholastic coaching may use §67(g) beginning in 2026.
def aboveTeacher (x : Instructor) (is2026 : Bool) :=
  let year := if is2026 then 2026 else 2025
  let cap := if is2026 then 350 else 300
  if eligibleFacility year x.facility && x.job == .teacherInstructorCounselorPrincipalAide && x.hours ≥ 900
  then min cap (x.pedagogicalCurriculumOrStudentDevelopment162+x.qualifyingClassroomCost162-x.taxFreeOrReimbursed)
  else 0
def allInstruction (x : Instructor) :=
  x.pedagogicalCurriculumOrStudentDevelopment162+x.qualifyingClassroomCost162+
    x.nonathleticPEAndOtherInstructionOnly-x.taxFreeOrReimbursed

theorem split_classroom (x : Instructor) :
    aboveTeacher x false = Educator.allowed (educator x) ∧
    aboveTeacher x true ≤ 350 ∧
    aboveTeacher x true + supplementalEducator 2026 x (aboveTeacher x true) ≤ allInstruction x := by
  simp only [aboveTeacher,Educator.allowed,educator,supplementalEducator,allInstruction]
  grind
theorem instruction_outside_class (x : Instructor) (school : eligibleFacility 2026 x.facility)
    (coaches : x.job = .interscholasticSportsAdministratorOrCoach) (hours : 900 ≤ x.hours) :
    aboveTeacher x true = 0 ∧ supplementalEducator 2026 x 0 = allInstruction x := by
  simp [aboveTeacher,supplementalEducator,allInstruction,school,coaches,hours]
end TaxLaw.OrdinaryBase

import TaxLaw.AttributeAssets
import TaxLaw.ExemptCompensation
import TaxLaw.IncomeClaims
namespace TaxLaw.ExclusionLaw
open Lean
open Definitions
deriving instance Repr,FromJson,ToJson for Tuition
def ServicePermitted (p : Program) (r : Bool) :=
 r=false ∨ p=.healthCorps ∨ p=.armedForcesHealth ∨ p=.workCollege
theorem listed_exception (p : Program) (r : Bool) :
 ServicePermitted p r ↔ serviceBar r p=false := by
 cases p <;> cases r <;> simp [ServicePermitted,serviceBar]
theorem school_expenses (p : Scholarship) (v : Nat) :
 some (Definitions.excluded p)=some v ↔
 (p.degreeAtSchool170 ∧ ServicePermitted p.program p.requiredService →
   v=min (p.attendanceCosts+p.booksSuppliesEquipmentOrCourseFees) p.grant) ∧
 (¬(p.degreeAtSchool170 ∧ ServicePermitted p.program p.requiredService) → v=0) := by
 simp [Definitions.excluded,listed_exception,Nat.min_comm];grind
def EligibleTuition (x : Tuition) : Prop :=
 ServicePermitted x.program x.servicePayment ∧
 x.employeeOfAndEducationAtCoveredOrganizations ∧ x.forSelfOr132h ∧
 (x.highlyCompensated414q → x.substantiallySameTermsReasonableNondiscriminatoryGroup) ∧
 (x.graduate → x.graduateTeachingOrResearchAtThatSchool)
theorem graduate_waiver (x : Tuition) (v : Nat) :
 some (reduced x)=some v ↔ (EligibleTuition x → v=x.value) ∧ (¬EligibleTuition x → v=0) := by
 simp [EligibleTuition,reduced,listed_exception];grind

def serviceAward (k : Program) : Scholarship := ⟨true,18000,11250,1700,true,k⟩
def assistantship (teaches : Bool) : Tuition :=
 ⟨true,true,true,teaches,false,false,false,.usual,9000⟩

-- §127(d). Numerator / denominator is the fractional, nonnegative
-- cost-of-living adjustment under §1(f)(3) using base year 2025.
structure SchoolIndex where
  startYear : Nat
  adjustment : Nat
  denominator : Nat
  deriving Repr,ToJson,FromJson
def schoolCeiling (ca : Bool) (x : SchoolIndex) : Option Nat :=
 if ca || x.startYear≤2026 then some 5250
 else if x.denominator=0 then none
 else some (5250+50*((210*x.adjustment+x.denominator)/(2*x.denominator)))
theorem index_to_nearest (ca : Bool) (x : SchoolIndex) (v : Nat) :
 schoolCeiling ca x=some v ↔
 ((ca ∨ x.startYear<2027) ∧ v=5250) ∨
 (ca=false ∧ 2027≤x.startYear ∧ 0<x.denominator ∧
 v=5250+50*((210*x.adjustment+x.denominator)/(2*x.denominator))) := by
 simp [schoolCeiling];grind
theorem multiple_of_50 (ca : Bool) (x : SchoolIndex) (v : Nat)
 (h : schoolCeiling ca x=some v) : 5250≤v ∧ v%50=0 := by
 have k:=(index_to_nearest _ _ _).mp h
 omega

-- Applies to §17151 courses beginning after June 30, 1996.
-- Federal clause tests the benefit type under the modern text.
inductive StudyCost
 | instruction | requiredMaterials | retainedToolsOrSupplies | ownLoan221PrincipalOrInterest
 | mealsLodgingTravel | sportGameOrHobby | other
 deriving Repr,ToJson,FromJson,DecidableEq
structure Course where
 kind : StudyCost
 start : California.Date
 graduateAdvancedDegreeKind : Bool
 forEmployeesOwnEducation : Bool
 deriving Repr,ToJson,FromJson
def eligibleCourse (ca : Bool) (p : Course) : Option Bool :=
 if !p.start.valid then none else
 let classOK := p.kind == .instruction || p.kind == .requiredMaterials ||
                  (!ca && p.kind == .ownLoan221PrincipalOrInterest)
 some (classOK && p.forEmployeesOwnEducation &&
  (!ca || (p.start.stamp>19960630 && (!p.graduateAdvancedDegreeKind || p.start.year≥2000))))
theorem allowable_training (ca : Bool) (p : Course) (v : Bool) :
 eligibleCourse ca p=some v ↔ p.start.valid ∧ (v=true ↔ p.forEmployeesOwnEducation ∧
 (ca → p.start.stamp>19960630 ∧ (p.graduateAdvancedDegreeKind → 2000≤p.start.year)) ∧
 (p.kind=.instruction ∨ p.kind=.requiredMaterials ∨
  (p.kind=.ownLoan221PrincipalOrInterest ∧ ca=false))) := by
 simp [eligibleCourse,sameAnswer v];grind
def masters (y : Nat) : Course := ⟨.instruction,⟨y,9,10⟩,true,true⟩
end TaxLaw.ExclusionLaw

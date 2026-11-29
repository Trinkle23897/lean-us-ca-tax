import TaxLaw.EducationalExclusions
namespace TaxLaw.ExclusionLaw
open Lean
open Fringe

structure Affiliation where
 soleProprietor : Bool
 partnerClassed401c1 : Bool
 otherwiseEmployee : Bool
 outsideProgramAndLaborFoundBargainingUnit : Bool
 outsideProgramAndFTBFoundBargainingUnit : Bool
 goodFaithEvidenceAboutEducationalBenefits : Bool
 greatestOwnerShareAfterApplicableAttribution : Nat
 fullInterest : Nat
 deriving Repr, ToJson, FromJson

-- The ownership input also covers the owner to whom a spouse
-- or dependent is related. Stock under the federal rule uses
-- §1563(d),(e) excluding (e)(3)(C). CA uses capital/profits.
def participants (ca : Bool) (p : Affiliation) : Option (Bool × Bool × Bool) :=
 let e := p.soleProprietor || p.partnerClassed401c1 || p.otherwiseEmployee
 let bargaining := if ca then p.outsideProgramAndFTBFoundBargainingUnit
                         else p.outsideProgramAndLaborFoundBargainingUnit
 if p.fullInterest=0 ∨ p.greatestOwnerShareAfterApplicableAttribution>p.fullInterest then none else
 some (e,bargaining && p.goodFaithEvidenceAboutEducationalBenefits,
        decide (20*p.greatestOwnerShareAfterApplicableAttribution>p.fullInterest))
theorem counting_staff (ca : Bool) (p : Affiliation) (v : Bool × Bool × Bool) :
 participants ca p=some v ↔
 p.fullInterest>0 ∧ p.greatestOwnerShareAfterApplicableAttribution≤p.fullInterest ∧
 (v.1=true ↔ p.soleProprietor ∨ p.partnerClassed401c1 ∨ p.otherwiseEmployee) ∧
 (v.2.1=true ↔ p.goodFaithEvidenceAboutEducationalBenefits ∧
  (if ca then p.outsideProgramAndFTBFoundBargainingUnit else p.outsideProgramAndLaborFoundBargainingUnit)) ∧
 (v.2.2=true ↔ p.fullInterest < 20*p.greatestOwnerShareAfterApplicableAttribution) := by
 rcases v with ⟨a,b,c⟩;cases ca <;> simp [participants,sameAnswer a,sameAnswer b,sameAnswer c] <;> grind

def Passes (p : Program) : Prop :=
 p.notified ∧ p.separateWrittenEmployeePlan ∧ p.eligibleClassNondiscriminatory ∧
 p.cashChoice=false ∧ 20*p.ownerAndFamilyExpense≤p.employerExpense
theorem plan_limits (p : Program) : openPlan p ↔ Passes p := by simp [openPlan,Passes];grind

-- Funding, different utilization rates and a grade requirement
-- cannot disqualify a plan on their own. Use actual practices
-- as well as the written rules to test for a cash choice.
structure EducationProgram where
 ingredients : Program
 funded : Bool
 differentUtilization : Bool
 graduationOrGradeRequired : Bool
 deriving Repr, ToJson, FromJson
def qualifiedPlan (p : EducationProgram) := openPlan p.ingredients
theorem indifferent (p : EducationProgram) (v : Bool) :
 some (qualifiedPlan p)=some v ↔ (v=true ↔ Passes p.ingredients) := by
 simp [qualifiedPlan,plan_limits,sameAnswer v]

-- Amount protected by §127/§17151 with no deduction or credit,
-- additional nonoverlapping §132(j)(8) amount, remainder.
def scholarshipAndWork (ca : Bool) (p : Study) :=
 (study ca p, additional ca p, p.total-combined ca p)
def EducationalSupport (ca : Bool) (p : Study) (v : Nat × Nat × Nat) : Prop :=
 let bill := if ca then p.tuitionMaterials else p.tuitionMaterials+p.ownQualifiedLoan
 let working := if ca then p.eligibleWorkingFringeCA else p.eligibleWorkingFringeUS
 (Passes (if ca then p.ca else p.us) → v.1=min bill 5250) ∧
 (¬Passes (if ca then p.ca else p.us) → v.1=0) ∧
 v.2.1=min working (v.2.1+v.2.2) ∧ v.1+v.2.1+v.2.2=p.total
theorem expenses_once (ca : Bool) (p : Study) (v : Nat × Nat × Nat) :
 some (scholarshipAndWork ca p)=some v ↔ EducationalSupport ca p v := by
 rcases v with ⟨x,y,z⟩
 cases ca <;>
  simp [scholarshipAndWork,EducationalSupport,combined,additional,study,← plan_limits,Study.total] <;>
  split <;> grind
def training (owners : Nat) : Study :=
 let p:=Program.mk true true owners 100000 false true
 ⟨p,p,2000,4000,0,0,0⟩
def trainedStaff (share : Nat) : Affiliation :=
 ⟨false,true,false,false,false,false,share,10000⟩
end TaxLaw.ExclusionLaw

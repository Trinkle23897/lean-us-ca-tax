import TaxLaw.GeneralDependency
namespace TaxLaw.ParentLaw
open Lean
open OrdinaryBase PersonalCredit
def principal (c : Calendar) (b : Bool) : Claim152 :=
  ⟨.childLine .byBirth 0,⟨days c b == 365,false,false⟩,⟨false,false,.noJoint,true,true⟩,
   days c b,Kin.age c.childBorn,true,⟨[],[]⟩,⟨⟨false,false,false,0,false⟩,false,.other,false,false,0,0⟩,
   ⟨c.first.childSupport+c.second.childSupport+c.unrelatedSupport,(adult c b).childSupport,
    [⟨(adult c (!b)).childSupport,false,false⟩,⟨c.unrelatedSupport,false,false⟩]⟩,
   0,⟨true,0,.uncontested,none⟩,!residentChild c b,true⟩

theorem child_before_release (c : Calendar) (b : Bool) (f : proven c) :
    dependency152 (principal c b) = some (residentChild c b,false) := by
  have n : days c b ≤ 365 := by unfold days;grind [proven]
  have a : Kin.age c.childBorn < 19 := by grind [Kin.age,proven]
  have p : completeRecord (principal c b) := by
    cases b <;> simp [completeRecord,principal,fullSupport,adult] <;> grind [proven]
  have t : tests152 (principal c b) = residentChild c b := by
    simp [tests152,principal,basicChild,linkQC,childLineOK,parentChild,byBloodOrStep,qualifyingAge,a,residentChild]
  have g : commonGate (principal c b) = true ∧ consistentRule (principal c b) = true := by
    simp [commonGate,consistentRule,principal,sharedExceptions]
  rw [dependency152,p,g.1,g.2,t]
  cases r : residentChild c b <;> simp [testsRelative,principal,tiebreak,Kin.priority,validPriorityFacts,r]
-- An (e) finding changes who can claim, leaving custody unchanged.
theorem after_release (c : Calendar) (b : Bool) (f : proven c) :
    allowedDependent ⟨c,b⟩ =
     (dependency152 (principal c b)).map (fun before => before.1 != released (transferInput c)) := by
  rw [child_before_release c b f]
  simp [allowedDependent,f,claims,relinquished]
end TaxLaw.ParentLaw

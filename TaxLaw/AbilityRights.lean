import TaxLaw.SchoolAccountReturn
namespace TaxLaw.ExclusionLaw
open Lean
-- §529A(e). Age at onset is an attained age, not age
-- at opening or at distribution. No individual data required.
structure Disability where
 year : Nat
 onsetAge : Nat
 entitledSSAIIorXVIForImpairment : Bool
 filedByIndividualParentOrGuardianAndAcceptedForThisYear : Bool
 blind1614a2 : Bool
 medicallyDeterminableAndMarkedSevereLimits : Bool
 canCauseDeath : Bool
 lastedOrExpectedContinuousMonths : Nat
 signedDiagnosisBy1861r1Physician : Bool
 deriving Repr, ToJson, FromJson

def provesDisability (x : Disability) :=
 x.filedByIndividualParentOrGuardianAndAcceptedForThisYear &&
 x.signedDiagnosisBy1861r1Physician &&
 (x.blind1614a2 || (x.medicallyDeterminableAndMarkedSevereLimits &&
      (x.canCauseDeath || x.lastedOrExpectedContinuousMonths≥12)))
def DisabilityTest (x : Disability) : Prop :=
 (x.onsetAge<26 ∨ (x.onsetAge<46 ∧ x.year≥2026)) ∧
 (x.entitledSSAIIorXVIForImpairment ∨
   (x.filedByIndividualParentOrGuardianAndAcceptedForThisYear ∧
    x.signedDiagnosisBy1861r1Physician ∧
      (x.blind1614a2 ∨ x.medicallyDeterminableAndMarkedSevereLimits ∧
       (x.canCauseDeath ∨ x.lastedOrExpectedContinuousMonths≥12))))
def eligiblePerson (x : Disability) :=
 Savings.onset x.year x.onsetAge && (x.entitledSSAIIorXVIForImpairment || provesDisability x)
theorem onset_first (x : Disability) : eligiblePerson x ↔ DisabilityTest x := by
 have k : Savings.onset x.year x.onsetAge ↔ (x.onsetAge<26 ∨ (x.onsetAge<46 ∧ x.year≥2026)) := by
   simp [Savings.onset];split <;> omega
 simp [eligiblePerson,provesDisability,k,DisabilityTest,and_assoc]
-- The second bit is permission to infer benefits under SSA
-- Titles II, XVI, or XIX from certification. Always withheld.
def eligibility (ca : Bool) (x : Disability) : Option (Bool × Bool) :=
 if x.year<(if ca then 2016 else 2015) then none else some (eligiblePerson x,false)
theorem criteria_only (ca : Bool) (x : Disability) (v : Bool × Bool) :
 eligibility ca x=some v ↔ 2015≤x.year ∧ (ca → 2016≤x.year) ∧
 (v.1=true ↔ DisabilityTest x) ∧ v.2=false := by
 cases ca <;> cases v <;> simp [eligibility,← onset_first] <;> grind
def diagnosed (age y : Nat) : Disability := ⟨y,age,false,true,false,true,false,12,true⟩

-- §529A(c)(1)(C), (c)(2), (c)(4). The sibling rule
-- includes adoption treatment. Do not substitute §529 family.
structure ABLETransfer where
 sameOrRelated : Relationship529
 eligibleNewOwnerThisYear : Bool
 daysAfter : Nat
 previousTransferToAnyForBeneficiaryWithin12Months : Bool
 oldClosedByDay60 : Bool
 toNewAccountForPersonWithExistingAccount : Bool
 amountTransferred : Nat
 deriving Repr,ToJson,FromJson

def moves529A (x : ABLETransfer) :=
 let sibling:=x.sameOrRelated == .sibling152d2B && x.eligibleNewOwnerThisYear
 let rollover:=(sibling || x.sameOrRelated == .self) && x.daysAfter≤60 &&
                !x.previousTransferToAnyForBeneficiaryWithin12Months
 let keepsStatus:= !x.toNewAccountForPersonWithExistingAccount || (rollover && x.oldClosedByDay60)
 (if rollover && keepsStatus then x.amountTransferred else 0,keepsStatus,sibling)
abbrev NewOwner (x : ABLETransfer) : Prop :=
 x.eligibleNewOwnerThisYear ∧ x.sameOrRelated=.sibling152d2B
abbrev AccountMove (x : ABLETransfer) : Prop :=
 x.daysAfter≤60 ∧ (x.sameOrRelated=.self ∨ NewOwner x) ∧
   ¬x.previousTransferToAnyForBeneficiaryWithin12Months
theorem no_duplicate_account (x : ABLETransfer) (v : Nat × Bool × Bool) :
 some (moves529A x)=some v ↔
 (v.2.2=true ↔ NewOwner x) ∧
 (v.2.1=true ↔ (x.toNewAccountForPersonWithExistingAccount → AccountMove x ∧ x.oldClosedByDay60)) ∧
 v.1=(if AccountMove x ∧ v.2.1 then x.amountTransferred else 0) := by
 rcases v with ⟨m,s,b⟩
 cases e : x.toNewAccountForPersonWithExistingAccount <;>
   simp [AccountMove,NewOwner,moves529A,sameAnswer s,sameAnswer b,e,and_assoc,and_comm,or_comm] <;> grind
def transferDay (day : Nat) : ABLETransfer := ⟨.self,true,day,false,true,true,9000⟩
end TaxLaw.ExclusionLaw

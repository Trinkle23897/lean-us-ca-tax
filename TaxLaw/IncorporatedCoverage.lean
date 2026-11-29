import TaxLaw.MedicareAccount
namespace TaxLaw.ProtectedLaw
open Lean
-- The answer concerns only the specified provision. Whether there
-- is another exclusion or a deduction is a separate question.
inductive Rejected
 | hsa106d | hsa125d2D | qsehra106g | subsidy139A
 | eastPalestine118148s4 | coalGrant114113s343
 deriving Repr,ToJson,FromJson,DecidableEq
def rejectRef (code : Nat) (p : Rejected) : Option Bool :=
 let tag := match p with
 | .hsa106d | .qsehra106g => 1713104
 | .hsa125d2D => 1713105
 | .subsidy139A => 1713906
 | .eastPalestine118148s4 => 1713111
 | .coalGrant114113s343 => 1715804
 if code=tag then some false else none
theorem only_specified (code : Nat) (x : Rejected) (v : Bool) :
 rejectRef code x=some v ↔ v=false ∧
 ((code=1713104 ∧ (x=.hsa106d ∨ x=.qsehra106g)) ∨
  (code=1713105 ∧ x=.hsa125d2D) ∨ (code=1713906 ∧ x=.subsidy139A) ∨
  (code=1715804 ∧ x=.coalGrant114113s343) ∨
  (code=1713111 ∧ x=.eastPalestine118148s4)) := by
 cases x <;> simp [rejectRef] <;> grind
-- The price of the HSA coverage has already left federal
-- wage income. Change only the corresponding addback.
theorem separate_employer_dollars (h : TaxCode.Individual.Household) (a : California.Adjustments)
 (agi ss : Int) (previouslyExcluded : Nat) :
 California.stateAGI h { a with employerHSA := a.employerHSA+previouslyExcluded } agi ss =
 California.stateAGI h a agi ss+previouslyExcluded := by
 simp [California.stateAGI];omega

inductive RecoveryKind
 | specialSubsidy1860D22
 | interest (federalPaid : Bool) (actionToRecoverIRSSeizure5317c2 : Bool) (claimed5324 : Bool)
 | assistanceARPA9501a1 (eligibleUnder9501a3 : Bool)
 | other
 deriving Repr,ToJson,FromJson,DecidableEq
def relief139 (part : Char) (x : RecoveryKind × Nat) :=
 let qualifies:=match x.1 with
 | .specialSubsidy1860D22 => part=='A'
 | .interest f r c => part=='H' && f && r && c
 | .assistanceARPA9501a1 e => part=='I' && e
 | .other => false
 if qualifies then some x.2 else none
theorem designated_benefit (part : Char) (x : RecoveryKind × Nat) (v : Nat) :
 relief139 part x=some v ↔ v=x.2 ∧
 ((part='A' ∧ x.1=.specialSubsidy1860D22) ∨
  (part='I' ∧ x.1=.assistanceARPA9501a1 true) ∨
  (part='H' ∧ x.1=.interest true true true)) := by
 cases h : x.1 <;> simp [relief139,h] <;> grind
end TaxLaw.ProtectedLaw

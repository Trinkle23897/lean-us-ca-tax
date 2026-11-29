import TaxLaw.AblePriorities
import TaxLaw.EducationBonds
import TaxLaw.AssistedReturn
namespace TaxLaw.ExclusionLaw
open Lean
-- §135(c),(d). Elements used by any taxpayer for another
-- provision must be removed. True §102 gifts do not by
-- themselves consume a paid expense under §135(d)(1)(C).
inductive BondPurpose
 | tuition (requiredByEligibleInstitution529e5 sportGameOrHobby partOfDegreeProgram : Bool)
 | contribution (qualified529Or530 : Bool)
 | other
 deriving DecidableEq, Repr,ToJson,FromJson
def higher : BondPurpose → Bool
 | .tuition approved special deg => approved && (!special || deg)
 | .contribution allowed => allowed
 | .other => false
structure TuitionNet where
  payerSpouseOr151Dependent : Bool
  paidThisYear : Nat
  purpose : BondPurpose
  exempt117 : Nat
  designatedVeteransBenefits : Nat
  otherExemptAssistanceIncluding102 : Nat
  gifts102WithinOther : Nat
  qualifiedPlanPaymentWaiverOrReimbursement : Nat
  separateAmountUsedByAnyone25A529530 : Nat
  deriving Repr,ToJson,FromJson
def nonoverlap (x : TuitionNet) :=
 x.exempt117+x.designatedVeteransBenefits+(x.otherExemptAssistanceIncluding102-x.gifts102WithinOther)+
 x.qualifiedPlanPaymentWaiverOrReimbursement+x.separateAmountUsedByAnyone25A529530
def bondExpenses (x : TuitionNet) : Option Nat :=
 if x.gifts102WithinOther>x.otherExemptAssistanceIncluding102 then none else
 some (if x.payerSpouseOr151Dependent && higher x.purpose then x.paidThisYear-nonoverlap x else 0)
def CoveredPurpose : BondPurpose → Prop
 | .tuition e s d => e=true ∧ (s=true → d=true)
 | .contribution q => q=true
 | .other => False
theorem no_other_claims (x : TuitionNet) (v : Nat) :
 bondExpenses x=some v ↔ x.gifts102WithinOther≤x.otherExemptAssistanceIncluding102 ∧
 ((x.payerSpouseOr151Dependent ∧ CoveredPurpose x.purpose ∧
   v+min x.paidThisYear (nonoverlap x)=x.paidThisYear) ∨
  ((¬x.payerSpouseOr151Dependent ∨ ¬CoveredPurpose x.purpose) ∧ v=0)) := by
 cases w:x.purpose <;> simp [bondExpenses,higher,CoveredPurpose,w] <;> grind

def depositBasis (contributedAndInterestExcludedDueToDeposit : Nat × Nat) :=
 Norms.reducedBasis contributedAndInterestExcludedDueToDeposit.1 contributedAndInterestExcludedDueToDeposit.2
theorem no_extra_basis (x : Nat × Nat) (v : Nat) :
 depositBasis x=some v ↔ v+x.2=x.1 := (Norms.credit_lifetime 2025 2025 x.1 x.2 v).2.2

-- The triggering phrase in §135(d)(4) is discretionary.
def bondingRegulation (necessaryOrAppropriateIncludingRecordkeeping : Bool) :=
 if necessaryOrAppropriateIncludingRecordkeeping then some Mandate.mayPrescribe else none
theorem may_require_records (n : Bool) (v : Mandate) :
 bondingRegulation n=some v ↔ n ∧ v=.mayPrescribe := by simp [bondingRegulation,eq_comm]
def sports (degree : Bool) : TuitionNet :=
 ⟨true,7600,.tuition true true degree,1200,0,1800,1600,1400,3000⟩
end TaxLaw.ExclusionLaw

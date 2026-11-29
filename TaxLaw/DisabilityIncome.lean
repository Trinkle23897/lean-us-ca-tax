import TaxLaw.DisabilityScope
import TaxLaw.CreditLimit
import TaxLaw.EmployerHealthPlan
import TaxLaw.GainsLedger
namespace TaxLaw.Subclauses
open Lean
-- Use homogeneous portions. Excluded receipts are recorded separately.
inductive PensionTax where
  | annuity72 | employer105a | other
  deriving ToJson,FromJson,Repr,DecidableEq
structure Portion where
  taxable : Nat
  source : PensionTax
  replacesWagesWhileAbsentForPermanentTotalDisability : Bool
  planProvidesDisabilityRetirement : Bool
  paidAfterMandatoryAge : Bool
  accruedLeaveLumpSum : Bool
  deriving ToJson,FromJson,Repr
def Portion.wages (v : Portion) :=
  v.replacesWagesWhileAbsentForPermanentTotalDisability &&
  v.planProvidesDisabilityRetirement && !v.accruedLeaveLumpSum && !v.paidAfterMandatoryAge
def Portion.counts (v : Portion) := v.source != .other && v.wages
def Portion.income (v : Portion) := if v.counts then v.taxable else 0
theorem disability_wages (v : Portion) :
    v.counts ↔ (v.source = .annuity72 ∨ v.source = .employer105a) ∧
      v.replacesWagesWhileAbsentForPermanentTotalDisability ∧ v.planProvidesDisabilityRetirement ∧
      ¬v.accruedLeaveLumpSum ∧ ¬v.paidAfterMandatoryAge := by
  cases h : v.source <;> simp [Portion.counts, Portion.wages, h, and_assoc]
theorem taxable_portion (v : Portion) :
    (scopeUse (defineIncome (requestAt place12 true) v.counts)).localInference =
      some (.resolved (.member v.counts)) ∧ v.income ≤ v.taxable := by
  refine ⟨both_under65 _,?_⟩
  unfold Portion.income;split <;> omega
theorem employer_wage (amount : Nat) :
    HealthPay.inclusion (.employeeUntaxedFunding amount) = .included amount ∧
      Portion.income ⟨amount,.employer105a,true,true,false,false⟩ = amount := ⟨rfl,rfl⟩

inductive Documentation where
  | currentPhysician | authorizedVA210172
  | prior1983OrBeforeOrSignedLineB (partIICertifiedThree : Bool)
  | absent
  deriving ToJson,FromJson,Repr
def Documentation.ok : Documentation → Bool
  | .absent => false
  | .prior1983OrBeforeOrSignedLineB x => x
  | _ => true
structure FindingR where
  retiredOnDisabilityBeforeClose : Bool
  medicallyDeterminableAtRetirement : Bool
  thenPreventedAnySubstantialGainfulActivity : Bool
  expectedDeath : Bool
  actualOrExpectedContinuousMonths : Nat
  proof : Documentation
  deriving ToJson,FromJson,Repr
def FilingDisability (d : FindingR) :=
  d.retiredOnDisabilityBeforeClose && d.medicallyDeterminableAtRetirement &&
  d.thenPreventedAnySubstantialGainfulActivity &&
  (d.expectedDeath || 12 ≤ d.actualOrExpectedContinuousMonths) && d.proof.ok
theorem disability_finding (d : FindingR) :
    FilingDisability d ↔ d.retiredOnDisabilityBeforeClose ∧ d.medicallyDeterminableAtRetirement ∧
    d.thenPreventedAnySubstantialGainfulActivity ∧
    (d.expectedDeath ∨ 12 ≤ d.actualOrExpectedContinuousMonths) ∧ d.proof.ok := by
  simp [FilingDisability,and_assoc]
theorem no_short_spell (d : FindingR) (h : d.actualOrExpectedContinuousMonths < 12)
    (died : d.expectedDeath = false) : ¬FilingDisability d := by rw [disability_finding];grind
end TaxLaw.Subclauses

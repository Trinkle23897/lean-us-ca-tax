import TaxLaw.ExciseOnUnpaidFunding
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Termination)
/-- §4980(c)(1),(2); one kind of amount at a time. Classify
    receipt, employee distribution, §401(a)(2) refund or
    §420(f)(2)(B)(ii)(II) movement before the rate test. -/
inductive ReturnReason where
 | employerReceived | permittedPreTerminationEmployeeDistribution | required420Transfer
 | returnedPermissiblyBy401a2 (mistakeOfFact mistakeOfLaw returnedWithdrawalLiability
                                 originalQualificationFailed deductionFailed : Bool)
 deriving DecidableEq, Repr, ToJson, FromJson

structure PlanReceipt where
  qualifiedOrPriorDetermination : Bool
  employerAlwaysIncomeExempt : Bool
  governmental : Bool
  multi : Bool
  reason : ReturnReason
  cash : Nat
  propertyFMV : Nat
  deriving Repr, ToJson, FromJson

def exceptedReturn (q : PlanReceipt) :=
 match q.reason with
 | .employerReceived => false
 | .permittedPreTerminationEmployeeDistribution | .required420Transfer => true
 | .returnedPermissiblyBy401a2 fact law withdraw initial deduction =>
      fact || initial || deduction || (q.multi && (law || withdraw))

def countedReturn (q : PlanReceipt) :=
 if q.qualifiedOrPriorDetermination && !q.employerAlwaysIncomeExempt && !q.governmental && !exceptedReturn q
 then q.cash+q.propertyFMV else 0

def ReversionCode (q : PlanReceipt) :=
  q.qualifiedOrPriorDetermination ∧ ¬q.employerAlwaysIncomeExempt ∧ ¬q.governmental ∧
  match q.reason with
  | .employerReceived => True
  | .returnedPermissiblyBy401a2 fact law withdraw initial deduction =>
        ¬fact ∧ ¬initial ∧ ¬deduction ∧ ((law ∨ withdraw) → ¬q.multi)
  | _ => False

theorem plan_and_reversion_exclusions (q : PlanReceipt) (n : Nat) :
    some (countedReturn q)=some n ↔
      (ReversionCode q ∧ n=q.cash+q.propertyFMV) ∨ (¬ReversionCode q ∧ n=0) := by
  cases r:q.reason <;> simp [countedReturn,exceptedReturn,ReversionCode,r] <;> grind

def MinimumTransfer (t : EmployeePlan.Termination) :=
  t.replacementOtherwiseQualified ∧ 95*t.employedActive ≤ 100*t.alsoActiveInReplacement ∧
    t.maximumRevertible ≤ 4*(t.directReplacementBeforeReversion+t.timelyAmendmentBenefitPV)

theorem larger_transfer_still_qualifies (x : EmployeePlan.Termination) :
    EmployeePlan.replacement x ↔ MinimumTransfer x := by
  simp [EmployeePlan.replacement,MinimumTransfer];grind

/-- Exclude withdrawn plans, nonqualifying transfers, attribution
    and accounting items from the separate company example below.
    The amount here is the net reversion after all exclusions. -/
def reversionTax (t : EmployeePlan.Termination) : Option (Bool × Nat) :=
  if t.netReversion>t.maximumRevertible || t.alsoActiveInReplacement>t.employedActive then none
  else some (EmployeePlan.replacement t,EmployeePlan.terminationTaxCents t)

def StandardRate (t : EmployeePlan.Termination) :=
  MinimumTransfer t ∨ t.bankruptcyLiquidation ∨
     (t.proRataBenefitsOtherwiseQualified ∧ 20*t.maximumRevertible ≤ 100*t.proRataQualifiedBenefitPV)

theorem additional_thirty_points (x : EmployeePlan.Termination) (v : Bool × Nat) :
    reversionTax x = some v ↔
      x.netReversion ≤ x.maximumRevertible ∧ x.alsoActiveInReplacement ≤ x.employedActive ∧
      (v.1 ↔ MinimumTransfer x) ∧
      (StandardRate x → v.2=20*x.netReversion) ∧ (¬StandardRate x → v.2=50*x.netReversion) := by
  have r : EmployeePlan.lower x ↔ StandardRate x := by
    simp [EmployeePlan.lower,StandardRate,←larger_transfer_still_qualifies];grind
  cases v
  simp [reversionTax,EmployeePlan.terminationTaxCents,←larger_transfer_still_qualifies,←r];grind

/-- Rev. Rul. 2003-85, dollars for each unit of X. In this ruling
    §4980(d)(2)(B)(iii) exempts the full transfer from both taxes
    and bars deduction of the full transfer. -/
def companyM (unit : Nat) : EmployeePlan.Termination :=
  ⟨60*unit,40*unit,1000,950,20*unit,0,0,true,false,false⟩

theorem company_m_any_scale (unit : Nat) :
    reversionTax (companyM unit) = some (true,800*unit) ∧
    (companyM unit).netReversion+(companyM unit).directReplacementBeforeReversion=(companyM unit).maximumRevertible := by
  rw [additional_thirty_points]
  simp [MinimumTransfer,StandardRate,companyM]
  omega
end TaxLaw.RetirementLaw

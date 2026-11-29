import TaxLaw.CarePolicyStandard
namespace TaxLaw.ProtectedLaw
open Lean
open Conform
-- 2025 aggregated periodic payments for one insured. Respect
-- the insured's priority and exclude terminal benefits before
-- limiting the chronic portion. Reimbursements consume room.
def ltcAllowance (x : CarePeriod) := if validCare x then some (limitCare 420 x) else none
theorem periodic_and_reimbursed (x : CarePeriod) (v : LimitedCare) :
 ltcAllowance x=some v ↔ x.eligibilityAndAggregationVerified ∧ x.days≥1 ∧ x.days≤365 ∧
  v.perDiem=420*x.days ∧ v.limitAfterReimbursement=max x.incurredCosts v.perDiem-x.reimbursed ∧
  v.exemptInsured=min v.limitAfterReimbursement x.periodicIncludingChronic101gToInsured ∧
  v.exemptOthers=min (v.limitAfterReimbursement-v.exemptInsured) x.periodicIncludingChronic101gToOthers ∧
  v.exemptInsured+v.taxableInsured=x.periodicIncludingChronic101gToInsured ∧
  v.exemptOthers+v.taxableOthers=x.periodicIncludingChronic101gToOthers ∧
  v.outsideLimit=x.terminal101g := by
 cases v;simp [ltcAllowance,limitCare,validCare];grind

-- Benefit paid directly under contract, or paid on sale
-- or assignment of the death benefit. For chronic illness,
-- submit the net qualified expenses OR separately computed
-- unused allowance allocated to this payee under §7702B(d).
structure PaidWhileLiving where
 patient : CareStatus
 viaSaleTo : Option Viatical
 recipientOtherWithSpecifiedBusinessInsurableInterest : Bool
 medicareTest7702Bb1BIncluding2B : Bool
 allOtherApplicableStandards : Bool
 eligibleUnreimbursedExpensesOrRemainingPeriodicAllowance : Nat
 paid : Nat
 deriving Repr,ToJson,FromJson
def treatsAsDeath (x : PaidWhileLiving) :=
 if x.recipientOtherWithSpecifiedBusinessInsurableInterest || !x.viaSaleTo.all purchaserEligible then 0 else
 match statusOf x.patient with
 | .neither => 0
 | .terminal => x.paid
 | .chronic => if x.medicareTest7702Bb1BIncluding2B && x.allOtherApplicableStandards then
       min x.paid x.eligibleUnreimbursedExpensesOrRemainingPeriodicAllowance else 0
theorem death_classification (x : PaidWhileLiving) (v : Nat) :
 some (treatsAsDeath x)=some v ↔
 if ¬x.recipientOtherWithSpecifiedBusinessInsurableInterest ∧ x.viaSaleTo.all purchaserEligible then
  match statusOf x.patient with
  | .terminal => v=x.paid
  | .chronic => if x.allOtherApplicableStandards ∧ x.medicareTest7702Bb1BIncluding2B then
        v=min x.eligibleUnreimbursedExpensesOrRemainingPeriodicAllowance x.paid else v=0
  | .neither => v=0
 else v=0 := by
 cases h:statusOf x.patient <;> simp [treatsAsDeath,h,Nat.min_comm] <;> grind
def assignmentBenefit (m : Nat) : PaidWhileLiving :=
 ⟨prognosis m,some ⟨true,true,true,false,false⟩,false,true,true,5000,37000⟩
end TaxLaw.ProtectedLaw

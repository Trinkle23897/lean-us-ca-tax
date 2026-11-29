import TaxLaw.CharitableDrawOnBothReturns
import TaxLaw.BenefitFund
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Fund)
/-- §419(e)-(g). The insurance contract exclusions restrict (e)(3)(C)
    only. The service-recipient substitution also covers arrangements
    having the effect of a plan. -/
inductive WelfareVehicle where
 | club7Association9OrTrust17
 | nonexemptOrganization
 | regulatedAccount (insurerUnderContract life264a1 renewalGuaranteed
    onlyPermittedNonguaranteedRefundsOrDividends employerAccruesByPolicyYear : Bool)
 | other
 deriving Repr, DecidableEq, ToJson, FromJson

def holdsFund : WelfareVehicle → Bool
 | .club7Association9OrTrust17 | .nonexemptOrganization => true
 | .regulatedAccount insurer life renew refunds accrued =>
     !(insurer && (life || (!renew && refunds && accrued)))
 | .other => false

structure BenefitProgram where
 vehicle : WelfareVehicle
 establishedPlan : Bool
 operativeEquivalent : Bool
 employmentRelationship : Bool
 otherServiceRelationship : Bool
 providesBenefitThroughFund : Bool
 governedBy83h : Bool
 governedBy404IgnoringB2 : Bool
 governedBy404A : Bool
 deriving Repr, ToJson, FromJson

def welfareApplies (q : BenefitProgram) :=
  (q.establishedPlan || q.operativeEquivalent) && (q.employmentRelationship || q.otherServiceRelationship) &&
  q.providesBenefitThroughFund && !q.governedBy83h && !q.governedBy404IgnoringB2 && !q.governedBy404A &&
  holdsFund q.vehicle

def EligibleFund : WelfareVehicle → Prop
  | .other => False
  | .regulatedAccount insurer life renew refunds accrued =>
      insurer → ¬life ∧ (renew ∨ ¬refunds ∨ ¬accrued)
  | _ => True

def EmployerPlan419 (q : BenefitProgram) :=
  (q.establishedPlan ∨ q.operativeEquivalent) ∧ (q.employmentRelationship ∨ q.otherServiceRelationship) ∧
  q.providesBenefitThroughFund ∧ ¬(q.governedBy83h ∨ q.governedBy404IgnoringB2 ∨ q.governedBy404A) ∧
  EligibleFund q.vehicle

theorem nonguaranteed_policy_year (x : BenefitProgram) (v : Bool) :
    some (welfareApplies x) = some v ↔ (v ↔ EmployerPlan419 x) := by
  have vehicle (z : WelfareVehicle) : holdsFund z ↔ EligibleFund z := by
    cases z <;> simp [holdsFund,EligibleFund];grind
  have condition : welfareApplies x ↔ EmployerPlan419 x := by
    simp [welfareApplies,EmployerPlan419,vehicle,and_assoc]
  rw [←condition]; cases welfareApplies x <;> cases v <;> decide

inductive AccountClass where
 | outsideSubpart | noAccountCeiling | ordinaryCeiling
 deriving Repr, ToJson, DecidableEq

structure WelfareScope where
 employers : Nat
 highestShareBP : Nat
 individualExperienceRating : Bool
 separateFund : Bool
 underCollectiveAgreement : Bool
 employeeOnlyVEBA : Bool
 unaggregatedEmployees : Nat
 refundOnlyFromWholeFundExperience : Bool
 deriving Repr, ToJson, FromJson

def unlimited (q : WelfareScope) :=
  q.separateFund && (q.underCollectiveAgreement ||
    (q.employeeOnlyVEBA && q.unaggregatedEmployees ≥ 50 && q.refundOnlyFromWholeFundExperience))

def accountLimit (q : WelfareScope) : AccountClass :=
  if EmployeePlan.excludedPool q.employers q.highestShareBP q.individualExperienceRating then .outsideSubpart
  else if unlimited q then .noAccountCeiling else .ordinaryCeiling

theorem agreement_or_employer_group (q : WelfareScope) (v : AccountClass) :
    some (accountLimit q) = some v ↔
    ((v=.outsideSubpart ↔ q.employers>1 ∧ q.highestShareBP ≤ 1000 ∧ ¬q.individualExperienceRating) ∧
     (v≠.outsideSubpart → (v=.noAccountCeiling ↔ q.separateFund ∧ (q.underCollectiveAgreement ∨
       (q.employeeOnlyVEBA ∧ q.refundOnlyFromWholeFundExperience ∧ q.unaggregatedEmployees ≥ 50))))) := by
  have x : EmployeePlan.excludedPool q.employers q.highestShareBP q.individualExperienceRating ↔
           q.employers>1 ∧ q.highestShareBP ≤ 1000 ∧ ¬q.individualExperienceRating := by
    simp [EmployeePlan.excludedPool,and_assoc]
  have y : unlimited q ↔ q.separateFund ∧ (q.underCollectiveAgreement ∨
         (q.employeeOnlyVEBA ∧ q.refundOnlyFromWholeFundExperience ∧ q.unaggregatedEmployees ≥ 50)) := by
    simp [unlimited];grind
  rw [←x,←y]
  cases v <;> simp [accountLimit] <;> grind

/-- §419(c)(3)(C), calendar 2025, assuming no cessation of
    use. Exact numerator over 60, starting with service month. -/
structure CareCenter where
 qualifiesPrimarilyServingEmployeesChildren : Bool
 depreciableTangibleUSProperty : Bool
 serviceYear : Nat
 serviceMonth : Nat
 adjustedBasis : Nat
 deriving Repr, ToJson, FromJson

def centerShare (x : CareCenter) : Option Nat :=
  if x.serviceMonth=0 || x.serviceMonth>12 ||
     !x.depreciableTangibleUSProperty || !x.qualifiesPrimarilyServingEmployeesChildren then none
  else
    let start := x.serviceYear*12+x.serviceMonth
    let months := min 60 (2026*12+1-start) - min 60 (2025*12+1-start)
    some (x.adjustedBasis*months)

theorem first_and_last_month (x : CareCenter) (v : Nat) :
    centerShare x = some v ↔
      x.depreciableTangibleUSProperty ∧ x.qualifiesPrimarilyServingEmployeesChildren ∧
      1 ≤ x.serviceMonth ∧ x.serviceMonth ≤ 12 ∧
      v = x.adjustedBasis*(if x.serviceYear=2025 then 13-x.serviceMonth else
       if x.serviceYear=2020 then x.serviceMonth-1 else
       if 2020 < x.serviceYear ∧ x.serviceYear < 2025 then 12 else 0) := by
  have period (y m : Nat) (h : 1 ≤ m ∧ m ≤ 12) :
    min 60 (2026*12+1-(y*12+m)) - min 60 (2025*12+1-(y*12+m)) =
       (if y=2025 then 13-m else if y=2020 then m-1 else if 2020<y ∧ y<2025 then 12 else 0) := by
    split <;> (try split) <;> (try split) <;> omega
  simp [centerShare]
  grind

def servicesPlan : BenefitProgram := ⟨.nonexemptOrganization,false,true,false,true,true,false,false,false⟩
def refundContract (booked : Bool) : BenefitProgram :=
  {servicesPlan with vehicle := .regulatedAccount true false false true booked}
end TaxLaw.RetirementLaw

import TaxLaw.DebtAndService
namespace TaxLaw.ProtectedLaw
open Lean
open Uniform
def stipend (x : Volunteer) :=
 if x.memberFireOrMedicalOrganization && x.requiredLocalServicesWrittenAgreement &&
    x.monthsServed≤12 && x.qualifiedTaxBenefit≤x.taxesBeforeBenefit
 then some (volunteerEffect x) else none
theorem count_only_remainder (x : Volunteer) (v : Nat × Nat × Nat) :
 stipend x=some v ↔ x.memberFireOrMedicalOrganization ∧ x.requiredLocalServicesWrittenAgreement ∧
 x.monthsServed≤12 ∧ v.2.1+x.qualifiedTaxBenefit=x.taxesBeforeBenefit ∧
 v.1=x.qualifiedTaxBenefit+min x.localPayment (50*x.monthsServed) ∧
 v.2.2+min x.serviceExpenses (v.1-x.qualifiedTaxBenefit)=x.serviceExpenses := by
 simp [stipend,volunteerEffect,paymentLimit];grind
inductive Work139
 | lawEnforcement | firefighter | paramedic | emt | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure AidPay where
 taxYearStarting : Nat
 job : Work139
 clause402c8B : Nat
 relatedPensionOrAnnuityOtherwiseIncludible : Nat
 alsoRelatedPeriodic104a1PaymentsEndingAtRetirementAge : Nat
 portionDaysOfPrecedingTwelveMonths? : Option Nat
 deriving Repr,ToJson,FromJson
-- Annualized amount is a rational number. Keep numerator and
-- denominator separate through the pension cap, including in a leap year.
def responderPay (x : AidPay) : Option (Nat × Nat) :=
 let d:=x.portionDaysOfPrecedingTwelveMonths?.getD 365
 if x.taxYearStarting≥2027 && x.job != .other && 3≤x.clause402c8B && x.clause402c8B≤6 &&
     0<d && d≤365 then
    some (min (d*x.relatedPensionOrAnnuityOtherwiseIncludible)
              (365*x.alsoRelatedPeriodic104a1PaymentsEndingAtRetirementAge),d)
 else none
theorem disability_cap (x : AidPay) (v : Nat × Nat) :
 responderPay x=some v ↔ x.taxYearStarting>2026 ∧ x.job≠.other ∧
 x.clause402c8B∈[3,4,5,6] ∧ v.2=x.portionDaysOfPrecedingTwelveMonths?.getD 365 ∧
 0<v.2 ∧ v.2≤365 ∧
 v.1=min (365*x.alsoRelatedPeriodic104a1PaymentsEndingAtRetirementAge)
         (v.2*x.relatedPensionOrAnnuityOtherwiseIncludible) := by
 rcases v with ⟨a,b⟩
 simp [responderPay];grind
def officer139C (year : Nat) : AidPay := ⟨year,.firefighter,4,40000,3101,some 31⟩
def rescuer139B (m : Nat) : Volunteer := ⟨true,true,m,370,150,500,245⟩
end TaxLaw.ProtectedLaw

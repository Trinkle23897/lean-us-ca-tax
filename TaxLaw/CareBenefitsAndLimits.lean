import TaxLaw.CoverageBefore1997
namespace TaxLaw.DefinitionLaw
open Lean
open Conform (CarePeriod LimitedCare)
inductive ReceivedAs where
 | ordinaryBenefit | dividend808
 | completeSurrenderOrCancellation (priorAllowableExclusionOrDeduction : Nat)
 | otherPremiumRefund
 deriving Repr,DecidableEq,ToJson,FromJson
structure Receipt where
  companyPlan : Bool
  periodicTerms : Bool
  coverage : Covered
  nature : ReceivedAs
  dollars : Nat
  deriving Repr,ToJson,FromJson
structure HealthTreatment where
 accidentHealthAndRenewable816 : Bool
 employerPlanAsHealth : Bool
 premiumIsInsuranceExpense213SubjectToRiderException : Bool
 injuryOrSicknessMedicalReimbursementBeforeDailyLimit : Bool
 requiredRefundIncome : Option Nat
 deriving Repr,DecidableEq,ToJson
def taxRefund (x : Receipt) : Option Nat :=
 match x.nature with
 | .completeSurrenderOrCancellation n => some (Conform.onSurrenderOrCancellation x.dollars n)
 | _ => none
def treated (x : Receipt) : Option HealthTreatment :=
 if filterPlan x.coverage then
   some ⟨true,x.companyPlan,x.periodicTerms,x.nature==.ordinaryBenefit,taxRefund x⟩ else none
theorem disbursement_and_refund (x : Receipt) (v : HealthTreatment) :
 treated x=some v ↔ ApprovedCare x.coverage ∧ v.accidentHealthAndRenewable816 ∧
    v.employerPlanAsHealth=x.companyPlan ∧ v.premiumIsInsuranceExpense213SubjectToRiderException=x.periodicTerms ∧
    (v.injuryOrSicknessMedicalReimbursementBeforeDailyLimit=true ↔ x.nature=.ordinaryBenefit) ∧
    (∀ a, v.requiredRefundIncome=some a ↔
       ∃ n, x.nature=.completeSurrenderOrCancellation n ∧ a=min x.dollars n) := by
 have check:=(qualified_terms x.coverage _).mp rfl
 have income (v : Option Nat) : v=taxRefund x ↔ (∀ a, v=some a ↔
      ∃ n,x.nature=.completeSurrenderOrCancellation n ∧ a=min x.dollars n) := by
      have item (a : Nat) : taxRefund x=some a ↔
        ∃ n,x.nature=.completeSurrenderOrCancellation n ∧ a=min x.dollars n := by
        unfold taxRefund; cases x.nature <;> simp [Conform.onSurrenderOrCancellation,eq_comm]
      simp only [←item]
      constructor
      · rintro rfl; simp
      · intro eq
        cases v with
        | some a => exact ((eq a).mp rfl).symm
        | none =>
          cases k:taxRefund x with
          | none => rfl
          | some b => exact (eq b).mpr k
 rw [←income,←check]
 cases v;unfold treated; grind

/-- IRS Rev. Proc. 2024-40 §2.62. The gross amount paid under
    §101(g) on terminal illness is outside this per-diem calculation. -/
def taxes8853 (p : CarePeriod) : Option LimitedCare :=
 if Conform.validCare p then some (Conform.limitCare 420 p) else none
def Statement (p : CarePeriod) (v : LimitedCare) :=
 p.eligibilityAndAggregationVerified ∧ p.days≥1 ∧ p.days≤365 ∧
 v.perDiem=420*p.days ∧ v.outsideLimit=p.terminal101g ∧
 v.limitAfterReimbursement=max v.perDiem p.incurredCosts-p.reimbursed ∧
 v.exemptInsured=min v.limitAfterReimbursement p.periodicIncludingChronic101gToInsured ∧
 v.taxableInsured+v.exemptInsured=p.periodicIncludingChronic101gToInsured ∧
 v.taxableOthers+v.exemptOthers=p.periodicIncludingChronic101gToOthers ∧
 v.taxableInsured+v.taxableOthers =
   p.periodicIncludingChronic101gToInsured + p.periodicIncludingChronic101gToOthers - v.limitAfterReimbursement
theorem one_insured_same_period (p : CarePeriod) (v : LimitedCare) :
    taxes8853 p=some v ↔ Statement p v := by
 cases v; simp [taxes8853,Conform.validCare,Conform.limitCare,Statement,and_assoc]; omega
end TaxLaw.DefinitionLaw

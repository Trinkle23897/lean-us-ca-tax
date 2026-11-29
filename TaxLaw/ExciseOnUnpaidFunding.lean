import TaxLaw.PensionSponsorNotices
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Financials Assessment FundType Condition)
/-- Rulings and special late-payment determinations are inputs.
    This is the existing fundReview path, before any discretionary
    waiver or independent §4971(f) charge. -/
def ordinaryTaxPlan (x : Financials) :=
  match x.kind with
  | .company _ => x.beginningYearOutlook.isNone && x.singleEmployerRestrictions.isSome
  | .multi _ => x.beginningYearOutlook.isSome && x.singleEmployerRestrictions.isNone
  | .csec _ => x.beginningYearOutlook.isNone && x.singleEmployerRestrictions.isNone
  | .purchase .. => false

def assessedFunding (x : Financials) := (EmployeePlan.fundReview x).toOption

def VerifiedFunding (x : Financials) (v : Assessment) :=
  let c := v.multiStatus.getD .normal
  x.valuationAdjustmentsStatusDeadlineAndNoOtherReliefConfirmed ∧ ordinaryTaxPlan x ∧
    (x.requiredBenchmarkIfFailed.isSome → EmployeePlan.rehab c ∨ c=.serious) ∧
    (x.sponsorDaysLate>0 → EmployeePlan.rehab c ∨ v.needsCSECRestoration) ∧
    (x.unpaidImprovementOrRehabContributions>0 → c≠.normal) ∧
    x.sponsorDaysLate≤365 ∧ x.uncorrectedAtClosedTaxPeriod≤v.chargeBase

def shortAll (x : Financials) (unpaid : Nat) :=
  match x.kind with
  | .company y => unpaid+y.olderStillUnpaid
  | _ => unpaid

def UnpaidFunding (x : Financials) (r : Assessment) :=
  let c := r.multiStatus.getD .normal
  Standard412 x.kind r.minimumRemaining ∧
  r.multiStatus=x.beginningYearOutlook.map EmployeePlan.evaluate ∧
  r.chargeBase=(match x.requiredBenchmarkIfFailed with
    | some needed => max r.minimumRemaining needed
    | none => if EmployeePlan.rehab c then 0 else shortAll x r.minimumRemaining) ∧
  r.firstExciseCents=r.chargeBase*(if r.multiStatus.isSome then 5 else 10) ∧
  r.secondExciseCents=100*x.uncorrectedAtClosedTaxPeriod ∧
  r.lateContributionTaxCents=100*x.unpaidImprovementOrRehabContributions ∧
  r.sponsorLateTaxCents=(if x.sponsorDaysLate=0 then 0 else
    if r.needsCSECRestoration then 10000*x.sponsorDaysLate else
    if EmployeePlan.rehab c then max (5*r.minimumRemaining) (110000*x.sponsorDaysLate) else 0)

theorem base_and_additional_tax (x : Financials)
    (h : VerifiedFunding x (EmployeePlan.taxes x)) : UnpaidFunding x (EmployeePlan.taxes x) := by
  have after := h.2.2.2.2.2.2
  refine ⟨(contribution_or_account _ _).mp rfl,rfl,?_,rfl,?_,rfl,?_⟩
  · cases k:x.kind <;> cases e:x.requiredBenchmarkIfFailed <;> simp [EmployeePlan.taxes,shortAll,k,e]
  · change 100 * min (EmployeePlan.taxes x).chargeBase x.uncorrectedAtClosedTaxPeriod = _
    rw [Nat.min_eq_right after]
  · simp [EmployeePlan.taxes]

theorem contribution_and_excise (x : Financials) (v : Assessment) :
    assessedFunding x=some v ↔ VerifiedFunding x v ∧ v=EmployeePlan.taxes x ∧ UnpaidFunding x v := by
  let z := EmployeePlan.taxes x
  let c := z.multiStatus.getD .normal
  let problem := !x.valuationAdjustmentsStatusDeadlineAndNoOtherReliefConfirmed || !ordinaryTaxPlan x ||
      (x.requiredBenchmarkIfFailed.isSome && !(EmployeePlan.rehab c) && c != .serious) ||
      (x.sponsorDaysLate > 0 && !(EmployeePlan.rehab c || z.needsCSECRestoration)) ||
      (x.unpaidImprovementOrRehabContributions > 0 && c == .normal) ||
      x.sponsorDaysLate > 365 || x.uncorrectedAtClosedTaxPeriod > z.chargeBase
  have h : ¬problem ↔ VerifiedFunding x z := by simp [problem,VerifiedFunding,c];grind
  have check : assessedFunding x = if problem then none else some z := by
    cases k:x.kind <;>
      simp only [problem,ordinaryTaxPlan,assessedFunding,EmployeePlan.fundReview,c,z,k] <;>
      split <;> rfl
  rw [check]
  change _ ↔ VerifiedFunding x v ∧ v=z ∧ _
  by_cases b:problem
  · simp [b];grind
  · have a := h.mp b
    have u := base_and_additional_tax x a
    change UnpaidFunding x z at u
    simp [b];grind

def normalAccrual : EmployeePlan.CompanyPlan :=
  ⟨975000,1000000,40000,13000,0,0,20000,0⟩
end TaxLaw.RetirementLaw

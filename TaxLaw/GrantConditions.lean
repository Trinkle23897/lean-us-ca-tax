import TaxLaw.IndustrialCredits

namespace TaxLaw.Incentives
open SourceReading

theorem budget_missing (p : Member) :
    dues {p with annualFactorBPAndBudgetedCap := none} = none ∧
    dues {p with annualFactorBPAndBudgetedCap := some (0,0)} = some (0,0,0,0) := by
  simp [dues, DRD.ratio]

theorem contractual_ceiling (p : Agreement) (h : approvedAgreement p) :
    (compete p).1.earned*5 ≤ p.fiscalPool ∧ bidLimit 2025 = 28000000 := by
  simp only [approvedAgreement,Bool.and_eq_true,decide_eq_true_eq] at h
  dsimp [compete,grant,bidLimit]
  omega

theorem rent_substitution (p : Sublease) (ended : !p.duringTerm)
    (renewed : p.laterSeasonSameAlternativeClaimed) :
    alternativeUse p = (true,p.stages,p.durationDays) := by simp_all [alternativeUse]

end TaxLaw.Incentives

namespace TaxLaw.Marketplace

theorem assignment_year :
    let years : List California.Date := [⟨2025,1,1⟩,⟨2025,7,1⟩,⟨2026,1,1⟩]
    startDate years (.chapter24 2025) = some 20250701 ∧
    startDate years (.backup ⟨2025,1,1⟩) = some 20250101 := by decide +kernel

theorem home_labor (q : Complex) (multi : q.multifamily) :
    homeGrant {q with prevailingWages := true} = 5*homeGrant {q with prevailingWages := false} := by
  simp [homeGrant,multi]; split <;> simp [Nat.mul_comm]

end TaxLaw.Marketplace

namespace TaxLaw.EmployerCredit

theorem direct_exception (q : TrialBenefit) (offshore : !q.here)
    (ineligible : !q.inadequateUSPopulation || !q.domesticOrUnrelatedProvider) :
    eligibleSavings q = false := by simp_all [eligibleSavings]; grind

theorem initial_pay (n : Nat) : payrollSubstitute 90 n = 0 ∧ payrollSubstitute 91 n ≤ 4000 := by
  dsimp [payrollSubstitute,DRD.ratio]; omega

theorem full_pay (q : Leave) (h : 100 ≤ q.replacedPctExcludingStateMandate) :
    payLeave q = DRD.ratio 1 4 (min q.qualifiedPaidFirstTwelveWeeks q.usualPayForLeave) := by
  simp [payLeave,Nat.min_eq_left h,DRD.ratio]; omega

theorem closed_program (last : Nat) (h : last < 2025) {α : Type} (f : α → Nat) (x : α) :
    (termCredit last f).run (SourceReading.Subject.mk (some true) (2025,x)) =
      SourceReading.Decision.outside := by
  change SourceReading.applyWhen (SourceReading.Subject.mk (some true) (2025,x)) (decide (2025 ≤ last)) (f x) = _
  simp [SourceReading.applyWhen,SourceReading.unavailable,show ¬2025 ≤ last by omega]

end TaxLaw.EmployerCredit

namespace TaxLaw.Production

theorem track_out_of_miles (cost : Nat) : maintained 0 cost = 0 := by simp [maintained, DRD.ratio]

theorem older_window (special late : Bool) (date : Nat) (h : date < 20100101) :
    historicalSales special late date < 20250101 := by
  unfold historicalSales; split <;> (try split) <;> omega

theorem nuclear_reduction (x : Nuclear) (h : 16*(1000*x.grossAfterSpecialRules-26*x.kwh) ≥ 300*x.kwh) :
    emissionFree x = 0 := by simp [emissionFree,Nat.sub_eq_zero_of_le h,DRD.ratio]

theorem expiration (p : Certificate) (years : Nat) (late : 12*years < p.serviceWithinMonths) :
    eligibleProject p years = false := by
  simp [eligibleProject,show ¬p.serviceWithinMonths ≤ 12*years by omega]

end TaxLaw.Production

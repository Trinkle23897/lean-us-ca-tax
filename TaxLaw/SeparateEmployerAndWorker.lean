import TaxLaw.RetirementEdgesOfPayroll
namespace TaxLaw.RetirementLaw
open Lean
theorem exact_employee_and_company (x : EmployeePlan.Job) (t : EmployeePlan.Statement)
    (h : EmployeePlan.payroll x = .ok t) : PayStatements x t := by
  simp only [EmployeePlan.payroll] at h
  split at h
  · obtain ⟨permitted,second⟩ := unlessError _ _ _ h
    have limit : EmployeePlan.permitted x.contribution := by simpa using permitted
    obtain ⟨_,third⟩ := unlessError _ _ _ second
    obtain ⟨worker,calculated,job⟩ := fromStep _ _ third
    obtain ⟨firm,assessed,result⟩ := fromStep _ _ job
    have eq := Except.ok.inj result
    subst t
    have both : AnnualAdditions x.contribution
        (EmployeePlan.catchup x.contribution,EmployeePlan.annual x.contribution) :=
      (additions_without_catchup ..).mp (by simp [taxAndAdditions,limit])
    refine ⟨both, (employer_prior_first ..).mp rfl, ?_,rfl,calculated,assessed,rfl⟩
    have allowed := both.1
    change x.contribution.electiveTraditional+x.contribution.electiveRoth ≤ _ at allowed
    change (x.contribution.eligibleCompensation-x.contribution.electiveTraditional)+
               x.contribution.electiveTraditional = x.contribution.eligibleCompensation
    omega
  · cases h
end TaxLaw.RetirementLaw

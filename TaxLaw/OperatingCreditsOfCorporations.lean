import TaxLaw.AppliedResearchOnBothForms
import TaxLaw.DeferredWagesOnBothForms
namespace TaxLaw.ExpenseLaw
open Lean
open RetirementLaw (unlessError fromStep)

def PostedCompanyResearch (x : Research.Firm) (v : Research.Result) :=
  SameMethod .createResearch x.usQRE x.reducedUS .coordination v.federal.grossCredit v.federal.credit ∧
  SameMethod .companyResearch x.caQRE x.reducedCA .companyOffset v.california.grossCredit v.california.credit ∧
  v.federal.usedCredit+v.federal.unusedCredit=v.federal.credit.earned ∧
  v.california.usedCredit+v.california.unusedCredit=v.california.credit.earned ∧
  v.company.netTax=v.company.federal.netTax+v.company.california.tax

theorem corporation_uses_asc (x : Research.Firm) (v : Research.Result)
    (ok : Research.calculate x = .ok v) : PostedCompanyResearch x v := by
  cases a : x.company.state.apportionment <;>
    simp only [Research.calculate,a] at ok <;> try contradiction
  obtain ⟨_,next⟩ := unlessError _ _ _ ok
  cases b : x.priorElection <;> simp only [b] at next
  all_goals try split at next <;> try contradiction
  all_goals
    obtain ⟨t,_,posted⟩ := fromStep _ _ next
    have eq := Except.ok.inj posted
    subst v
    exact ⟨(ordinary_research_choice ..).1,(ordinary_research_choice ..).2.2,
       Research.credit_remaining ..,Research.credit_remaining ..,(Research.current_deduction ..).2⟩

def PostedCompanyAccess (x : Incentives.Firm) (v : Incentives.Disability) :=
   Gives .accessibility (.access ⟨2025,x.plan⟩) (.access v.federalExpenseAddBack) ∧
   Gives .caCorpAccess (.access ⟨2025,x.plan⟩) (.access v.stateExpenseAddBack) ∧
   v.outcome.usedCA=v.stateExpenseAddBack ∧
   Incentives.oneCompany "23642" (x.profitAfterFullExpense+v.federalExpenseAddBack)
      (x.profitAfterFullExpense+v.stateExpenseAddBack) v.federalExpenseAddBack v.stateExpenseAddBack=.ok v.outcome

theorem both_access_addbacks (x : Incentives.Firm) (v : Incentives.Disability)
    (ok : Incentives.company x=.ok v) : PostedCompanyAccess x v := by
  unfold Incentives.company at ok
  obtain ⟨check,step⟩ := unlessError _ _ _ ok
  obtain ⟨a,both,next⟩ := fromStep _ _ step
  obtain ⟨yes,entry⟩ := unlessError _ _ _ next
  have confirmed : x.plan.businessTypeAggregationAndAllExpensesConfirmed := by
     simp only [Bool.or_eq_true,Bool.not_eq_true'] at check
     grind
  have same : a.usedCA=Incentives.earnedAccess true x.plan := by simpa using yes
  have eq := Except.ok.inj entry
  subst v
  have u : accessCredit false ⟨2025,x.plan⟩=some (Incentives.earnedAccess false x.plan) := by
     simp [accessCredit,readyAccess,confirmed]
  have c : accessCredit true ⟨2025,x.plan⟩=some (Incentives.earnedAccess true x.plan) := by
     simp [accessCredit,readyAccess,confirmed]
  exact ⟨(entered ..).mpr (liftRule .access u),(entered ..).mpr (liftRule .access c),same,both⟩
end TaxLaw.ExpenseLaw

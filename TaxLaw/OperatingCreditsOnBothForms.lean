import TaxLaw.ReferenceCertificates
namespace TaxLaw.ExpenseLaw
open Lean
def AsFiled (x : QBI.ReturnFacts) (v : Personal.Output) :=
    BookOnForms x v ∧
    Gives .qualifiedBusiness (.qualified x) (.qualified ((electedBook x).underA,(electedBook x).cooperativeG)) ∧
    Gives .caQualifiedBusiness (.qualified x) (.qualified (0,0))

theorem filed_both_qbi (p : QBI.ReturnFacts) (v : Personal.Output) (h : BookOnForms p v) :
    AsFiled p v := by
  refine ⟨h,(entered ..).mpr ?_,(entered ..).mpr ?_⟩
  · exact liftRule Reply.qualified h.2.2.1
  · exact liftRule Reply.qualified h.2.2.2.1

theorem qbi_in_main_entry (x : Personal.Input) (q : QBI.Account) (v : Personal.Output)
   (valid : QBI.valid q) (ok : Personal.calculate (QBI.withBook x (some q))=.ok v) :
   ∃ f g, AsFiled (formedBook f v g q) v := by
  obtain ⟨f,g,p⟩ := used_on_the_filed_form x q v valid ok
  exact ⟨f,g,filed_both_qbi _ _ p⟩

theorem consistent_book (s : SoleBusiness) (r : AnnualBusiness) (v : BusinessReport)
   (ok : jointOwner s r=.ok v) : v.amounts=r := by
  unfold jointOwner at ok
  cases h : ScheduleProfitsValid s r <;> simp [h] at ok
  cases h : solePreCredit s r <;> simp [h,Except.map] at ok
  subst v
  rfl

def PostedAccess (s : AccessibleTrade) (v : BusinessReport) :=
  Gives .accessibility (.access ⟨2025,s.credit⟩) (.access v.amounts.usCredit) ∧
  Gives .caAccess (.access ⟨2025,s.credit⟩) (.access v.amounts.caCredit) ∧
  v.amounts.usExpense+v.amounts.usCredit=s.cost ∧ v.amounts.caExpense+v.californiaUsed=s.cost ∧
  ∃ f g pre, AsFiled (formedBook f v.owner g (soleBook s.owner v.amounts)) v.owner ∧
    AccountedFor s.owner v.amounts pre v

theorem access_matches_returns (x : AccessibleTrade) (v : BusinessReport)
     (ok : accessibleTrade x=.ok v) : PostedAccess x v := by
  obtain ⟨u,c,f,g,b,book,used⟩ := expense_adjusted_after_claim _ _ ok
  cases h : usableDoor x <;> simp [accessibleTrade,h] at ok
  have confirmed : x.credit.businessTypeAggregationAndAllExpensesConfirmed := by
     simp [usableDoor] at h
     exact h.1.1.1.2
  have claim := consistent_book _ _ _ (reconciled_with_actual_claim _ _ _ _ ok)
  unfold PostedAccess
  rw [claim]
  have us : accessCredit false ⟨2025,x.credit⟩=some (x.current v.californiaUsed).usCredit := by
     simp [accessCredit,readyAccess,confirmed,AccessibleTrade.current]
  have ca : accessCredit true ⟨2025,x.credit⟩=some (x.current v.californiaUsed).caCredit := by
     simp [accessCredit,readyAccess,confirmed,AccessibleTrade.current]
  exact ⟨(entered ..).mpr (liftRule Reply.access us),(entered ..).mpr (liftRule Reply.access ca),
          by omega,by omega,f,g,b,filed_both_qbi _ _ book,used⟩

/-- The §§17201.1(a), 24365 schedules use the actual
    pre-TCJA rule in the 2014 GPO edition. -/
theorem matching_old_cost_rule (x : Experiment) (n : Nat × Nat) :
   (Gives .priorApproach (.schedule x) (.schedule n) ↔ Gives .electiveCosts (.schedule x) (.schedule n)) ∧
   (Gives .preTCJA (.schedule x) (.schedule n) ↔ Gives .electiveCosts (.schedule x) (.schedule n)) :=
   ⟨Iff.rfl,Iff.rfl⟩
end TaxLaw.ExpenseLaw

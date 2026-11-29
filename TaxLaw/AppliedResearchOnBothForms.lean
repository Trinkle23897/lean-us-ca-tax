import TaxLaw.OperatingCreditsOnBothForms
namespace TaxLaw.ExpenseLaw
open Lean
def filedHistory (history : Research.History) : Simplified :=
   ⟨2025,true,none,2025,history⟩

def SameMethod (code : Code) (history : Research.History) (reduced : Bool)
     (adjustment : Code) (gross : Nat) (net : Research.Coordination) :=
   Gives code (.asc (filedHistory history)) (.asc gross) ∧
   Gives adjustment (.adjusted (.regular,⟨gross,reduced⟩)) (.adjusted net)

theorem ordinary_research_choice (x : Research.History) (r : Bool) :
    SameMethod .createResearch x r .coordination (Research.asc false x)
       (Research.coordinate 2100 ⟨Research.asc false x,r⟩) ∧
    SameMethod .personResearch x r .stateOffset (Research.asc true x)
       (Research.coordinate 1230 ⟨Research.asc true x,r⟩) ∧
    SameMethod .companyResearch x r .companyOffset (Research.asc true x)
       (Research.caOffset .regular ⟨Research.asc true x,r⟩) :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

def PostedResearch (x : ResearchTrade) (v : ResearchOwner) :=
  let r := v.credit.amounts
  SameMethod .createResearch x.federalCosts x.reducedUS .coordination
    (Research.asc false x.federalCosts) (usEarned x) ∧
  SameMethod .personResearch x.stateCosts x.reducedCA .stateOffset
    (Research.asc true x.stateCosts) (caEarned x) ∧
  r.usCredit=(usEarned x).earned ∧ r.caCredit=(caEarned x).earned ∧
  v.remainingForeignFederalBasis+v.remainingOldDomesticBasis+r.usExpense+
       (usEarned x).reducesExpense=x.domestic+x.foreign+x.remainingDomestic2022to24 ∧
  r.caExpense+(caEarned x).reducesExpense=x.domestic+x.foreign ∧
  ∃ f g pre, AsFiled (formedBook f v.credit.owner g (soleBook x.owner r)) v.credit.owner ∧
      AccountedFor x.owner r pre v.credit

theorem research_matches_returns (x : ResearchTrade) (v : ResearchOwner)
    (h : researchTrade x=.ok v) : PostedResearch x v := by
  obtain ⟨a,b,f,g,pre,book,used⟩ := filed_research_accounts _ _ h
  have same : v.credit.amounts=researchAmounts x := by
    cases ok : x.valid <;> simp [researchTrade,ok] at h
    cases ok : jointOwner x.owner (researchAmounts x) <;> simp [ok,Except.map] at h
    subst v
    exact consistent_book _ _ _ ok
  unfold PostedResearch
  rw [same]
  exact ⟨(ordinary_research_choice ..).1,(ordinary_research_choice ..).2.1,
         rfl,rfl,a,b,f,g,pre,filed_both_qbi _ _ book,used⟩
end TaxLaw.ExpenseLaw

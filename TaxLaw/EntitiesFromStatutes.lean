import TaxLaw.EntityIncomeRules
namespace TaxLaw.EntityIncomeLaw
open Lean
def stated (code : Code) (x : Question) (response : Reply) :=
   consequence (ask code x)=.effect response

theorem rule_in_return (c : Code) (x : Question) (y : Reply) :
   stated c x y ↔ (findRule c x).result=some y := by
   change LiteralLaw.attach (program c) (some true) x = .effect y ↔ _
   rw [LiteralLaw.complete_effect]
   simp [program,ByText.Group.program,library,(findRule c x).correct y]

def exemptSources : List Code :=
   [.before2084,.chargeUS,.chargeCA,.siloUS,.siloCA,.creditUS]

def resultOnBoth (q : Filing) (r : TaxOnActivity) :=
   (∃ a,stated .before2084 (.procedure q.recognition) (.procedure a)) ∧
   stated .chargeUS (.joint q) (.joint r) ∧ stated .chargeCA (.joint q) (.joint r) ∧
   stated .siloUS (.silos q.federalLines) (.silos r.federal) ∧
   stated .siloCA (.silos q.californiaLines) (.silos r.california) ∧
   stated .creditUS (.offset (earnedCredit q r.federal.taxable)) (.offset r.foreignCredit) ∧
   r.combinedOrdinary=r.federalNet+r.californiaTax

theorem both_exempt_returns_follow (q : Filing) (r : TaxOnActivity)
   (h : onBothForms q = .ok r) : resultOnBoth q r := by
   have ok : computeUBIT q=some r := by
      unfold onBothForms at h
      split at h <;> grind
   obtain ⟨⟨a,found,_⟩,fs,cs,offset,_,_,t,_⟩ := (amounts_on_both_forms q r).mp ok
   refine ⟨⟨a,?_⟩,?_,?_,?_,?_,?_,t⟩
   all_goals apply (rule_in_return ..).mpr
   · exact congrArg (Option.map Reply.procedure) found
   · exact congrArg (Option.map Reply.joint) ok
   · exact congrArg (Option.map Reply.joint) ok
   · exact congrArg (Option.map Reply.silos) ((separate_less_one_deduction ..).mpr fs)
   · exact congrArg (Option.map Reply.silos) ((separate_less_one_deduction ..).mpr cs)
   · rw [offset]; rfl

def investmentSources : List Code :=
   [.fundCost,.stateFundTax,.fundPayments]

def investorDecision (s : Shareholder) (r : TwoReturns) :=
   stated .fundCost (.retained s.company) (.retained r.companyFederal) ∧
   stated .stateFundTax (.retained s.company) (.retained r.companyState) ∧
   stated .fundPayments (.reported s.ordinary) (.reported (Funds.eligible s.ordinary)) ∧
   r.companyBoth=r.companyFederal.total+r.companyState.total ∧
   (ownerStatement s).item.eligibleAfter854and857=(Funds.eligible s.ordinary).2 ∧
   Taxable.dividendReturn (ownerStatement s)=.ok r.shareholder

theorem company_to_individual (p : Shareholder) (v : TwoReturns)
    (h : companyAndHolder p = .ok v) : investorDecision p v := by
    obtain ⟨ok,us,ca,total,personal⟩ := (paired_filing ..).mp h
    have g : p.ordinary.adjustedGross>0 := by simp [participation] at ok; grind
    have r : ownerLimits p.ordinary=some (Funds.eligible p.ordinary) := by simp [ownerLimits,g]
    refine ⟨?_,?_,?_,total,rfl,personal⟩
    all_goals apply (rule_in_return ..).mpr
    · exact congrArg (Option.map Reply.retained) us
    · exact congrArg (Option.map Reply.retained) ca
    · exact congrArg (Option.map Reply.reported) r
end TaxLaw.EntityIncomeLaw

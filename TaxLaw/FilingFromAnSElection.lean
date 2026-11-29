import TaxLaw.SubSRules
namespace TaxLaw.SubSLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
def sourcesUsed : List Code :=
 [.choice,.entity,.member,.cost,.pay,.stateS,.income,.limits,.caChoice,.caBuilt,.adopted,.omitted]
def FiledElection (x : SoleS) :=
 ∃ r, FilingRule x.election r ∧ EligibleDay x.election r.lastBusinessDayStamp ∧
    Gives .choice (.elect x.election) (.elect r) ∧ Gives .stateS (.elect x.election) (.elect r)
theorem both_elections (x : SoleS) (ok : eligibleS x) : FiledElection x := by
 have k:(takesEffect x.election).any (·.california2025SIfContinued):=(Bool.and_eq_true_iff.mp ok).2
 cases e:takesEffect x.election <;>simp [e] at k
 rename_i r
 have s:=(election_dates ..).mp e
 refine ⟨r,s,s.2.2.mp k,?_,?_⟩ <;> rw [entered] <;> exact liftRule Reply.elect e
def BasisEntries (x : SoleS) (v : SmallFirm.Movement) :=
 Gives .member (.basis (shareBasis false x)) (.basis v) ∧
 Gives .cost (.basis (shareBasis false x)) (.basis v) ∧
 Gives .limits (.basis (shareBasis true x)) (.basis v) ∧
 Gives .pay (.cash (paidToOwner x)) (.cash ⟨false,0,x.cash,0⟩)
theorem matching_share_ledgers (x : SoleS) (h : factsComplete x)
    (p : basisUsed false x=basisUsed true x) : BasisEntries x (basisUsed false x) := by
 have m (ca : Bool) : move (shareBasis ca x)=some (basisUsed ca x):=by
   simp [move,SmallFirm.validBasis,shareBasis,basisUsed]
 refine ⟨?_,?_,?_,?_⟩
 · rw [entered];exact liftRule Reply.basis (m false)
 · rw [entered];exact liftRule Reply.basis (m false)
 · rw [entered,p];exact liftRule Reply.basis (m true)
 · rw [entered,←cash_reduces_only_stock x h];rfl
def TwoKOnes (x : SoleS) (v : TwoFilers) :=
 OneCashOwner x v ∧ FiledElection x ∧ BasisEntries x v.stockAndNote ∧
 Gives .income (.rental (activeCompany x)) (.rental v.californiaFirm) ∧
 Gives .entity (.regular (caS x)) (.regular (0,0,0)) ∧
 Gives .income (.regular (caS x)) (.regular (150,caTaxable (caS x),v.dueByFirm))
theorem two_shareholder_filings (x : SoleS) (v : TwoFilers) (h : activeS x=.ok v) :
 TwoKOnes x v := by
 have ok:=s_reconciliation x v h
 obtain ⟨e,_,c,w⟩:=ok.1
 have room:=(Bool.and_eq_true_iff.mp e).1
 have both:basisUsed false x=basisUsed true x:=by
   simp only [checkedLines,Bool.and_eq_true,beq_iff_eq] at c
   exact c.2
 refine ⟨ok,both_elections x e,?_,?_,?_,?_⟩
 · rw [w];exact matching_share_ledgers x room both
 · rw [w,entered];rfl
 · rw [entered];rfl
 · rw [w,entered]
   change some (Reply.regular (ordinaryS true (caS x)))=some (.regular (150,caTaxable (caS x),ownLevy x))
   rw [←(complete_levy x).1];rfl
end TaxLaw.SubSLaw

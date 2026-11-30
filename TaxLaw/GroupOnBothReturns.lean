import TaxLaw.CorporationsOperatingTogether
import TaxLaw.DeferredWagesOnBothForms
namespace TaxLaw.CompanyGroupLaw
open Lean
open Elections (Member MemberTax Consolidation Businesses memberTaxes combinedState filesGroup affiliated)

theorem ordinary_sales_base (u : Bool) (a b : GoodsTrade) (r : Apportioned)
    (h : apportion (sharePeriod u a b)=some r) :
    useSingle (sharePeriod u a b)=some (some r.here) := by
  let p := sharePeriod u a b
  have date : p.year=2025 := rfl
  have ordinary : ¬majorTrade p := by simp [p,majorTrade,sharePeriod,revenues,amountOf,category]
  obtain ⟨ready,method,_,ratio,ok,amount⟩ := (three_or_sales p r).mp h
  simp [codeMethod,date,ordinary] at method
  simp only [method,selectedRatio] at ratio
  rw [ratio] at amount ok
  exact (exception_to_one_factor p _).mpr
     (.inr ⟨by omega,ready,.inr ⟨ordinary,ok,by rw [amount]⟩⟩)

def MemberPosted (unit : Bool) (x other : GoodsTrade) (m : MemberTax) : Prop :=
   useSingle (sharePeriod unit x other)=some (some m.stateBase) ∧
   m.stateTax=(Corp.assessed (Corp.parameters Cases.company.state .franchise m.stateBase) false).tax ∧
   m.regularBase=x.profitBeforeStateTax-m.stateTax.toNat ∧
   m.poolable=(if x.dualLoss && !x.foreignUseException then max 0 m.regularBase else m.regularBase) ∧
   m.taxIfSeparate=(California.Equity.federal1120 m.regularBase.toNat).toNat

theorem member_posted (unit : Bool) (x other : GoodsTrade) (m : Member)
    (h : toMember x other=some m) : MemberPosted unit x other (memberTaxes unit m) := by
   simp only [toMember,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
   obtain ⟨a,ha,b,hb,rfl⟩ := h
   refine ⟨?_,rfl,rfl,rfl,rfl⟩
   cases unit
   · exact ordinary_sales_base _ _ _ _ ha
   · exact ordinary_sales_base _ _ _ _ hb

def FinalTax (v : Consolidation) : Prop :=
    let (a,b) := v.reports
    v.combinedCalifornia=a.stateTax+b.stateTax ∧
    v.combinedFederal=v.federalAllocated.1+v.federalAllocated.2 ∧
    v.combinedFederal=(if v.filedTogether then
       (California.Equity.federal1120 (a.poolable+b.poolable).toNat).toNat
       else a.taxIfSeparate+b.taxIfSeparate) ∧
    v.both=v.combinedCalifornia+v.combinedFederal

theorem group_totals (b : Businesses) (v : Consolidation) (h : Elections.filingPair b=.ok v) :
    v.ownershipFor1504=affiliated b.ownership ∧ v.filedTogether=filesGroup b.ownership ∧
    v.stateCombined=combinedState b ∧
    v.reports=(memberTaxes v.stateCombined b.parent,memberTaxes v.stateCombined b.daughter) ∧
    FinalTax v := by
  unfold Elections.filingPair at h
  obtain ⟨_,h⟩ := RetirementLaw.unlessError _ _ _ h
  have e := Except.ok.inj h
  subst v
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  simp only
  split
  · exact Elections.assigned ..
  · rfl

def JointAssessment (x : TwoTrades) (v : Consolidation) : Prop :=
  modeValid x ∧ dualTest x.directStock=some v.ownershipFor1504 ∧
  linkCheck (federalChain x)=some (v.ownershipFor1504,Elections.mayJoin (federalChain x),v.filedTogether) ∧
  (∃ control, votingControl x.board=some control ∧
    stateGroup (californiaDecision x control)=some ⟨control,false,v.stateCombined⟩) ∧
  MemberPosted v.stateCombined x.parent x.subsidiary v.reports.1 ∧
  MemberPosted v.stateCombined x.subsidiary x.parent v.reports.2 ∧ FinalTax v

theorem two_filing_decisions_one_liability (x : TwoTrades) (v : Consolidation)
    (h : combinedLiability x=.ok v) : JointAssessment x v := by
  cases found : preparePair x with
  | none => simp [combinedLiability,found] at h
  | some b =>
    simp only [combinedLiability,found] at h
    have ok : modeValid x := by
      cases e : modeValid x
      · simp [preparePair,e] at found
      · rfl
    simp only [preparePair,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,
               Bind.bind,Option.bind_eq_some_iff,Option.some.injEq] at found
    obtain ⟨i,stock,control,board,p,hp,s,hs,rfl⟩ := found
    obtain ⟨owns,files,state,returns,total⟩ := group_totals _ _ h
    have checked := (simultaneous_tests x.directStock i).mp stock
    simp only [companies] at owns files returns
    refine ⟨ok,?_,?_,⟨control,board,?_⟩,?_,?_,total⟩
    · simp [dualTest,checked.2.1,owns,affiliated,federalChain]
      exact checked.1
    · simp [linkCheck,owns,files,federalChain,checked.2.1]
    · simp [state,stateGroup,companies,californiaDecision,combinedState,Multistate.oneGroup,
             Multistate.includedGroup,Bool.and_comm]
    · rw [returns]; exact member_posted _ _ _ _ hp
    · rw [returns]; exact member_posted _ _ _ _ hs
end TaxLaw.CompanyGroupLaw

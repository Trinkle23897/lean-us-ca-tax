import TaxLaw.InvestorsWithLosses
namespace TaxLaw.CarryLaw
open Lean
open Loss Capital Periods
def ReportedBooks (x : StocksAndNOL) (p : Personal.Output) (v : StockBooks) :=
 wageLimit x ∧ Personal.calculate (plusStocks x 0 0 0 0)=.ok p ∧
 deduct (claimF x p)=some v.federalLimits ∧
 v.operating=stockBooks x p v.federalLimits ∧ paidAll x v.operating ∧
 Personal.calculate (paidReturn x v.operating)=.ok v.owner ∧ matched x p v.operating v.owner ∧
 v.remainingCapital=History.unused x.filing (lines x v.owner)
theorem the_two_returns (x : StocksAndNOL) (v : StockBooks) :
 stocksAndLoss x=.ok v ↔ ∃ p, ReportedBooks x p v := by
 constructor
 · intro ok
   unfold stocksAndLoss at ok
   by_cases g:wageLimit x=true <;>simp [g] at ok
   cases a:Personal.calculate (plusStocks x 0 0 0 0) <;>simp only [a,Except.bind] at ok <;>try contradiction
   rename_i p
   cases b:deduct (claimF x p) <;>simp only [b] at ok <;>try contradiction
   rename_i m
   unfold paidBooks at ok
   by_cases pay:paidAll x (stockBooks x p m)=true <;> simp [pay] at ok
   cases c:Personal.calculate (paidReturn x (stockBooks x p m)) <;>
      simp only [c,Except.bind] at ok <;>try contradiction
   rename_i out
   split at ok <;>try contradiction
   cases Except.ok.inj ok
   exact ⟨p,g,a,b,rfl,pay,c,by assumption,rfl⟩
 · rintro ⟨p,g,a,b,eq,pay,c,k,n⟩
   simp [stocksAndLoss,g,a,b,Except.bind,paidBooks,←eq,pay,c,k,←n]
theorem actual_vs_used (x : StocksAndNOL) (p : Personal.Output) (v : StockBooks)
    (ok : ReportedBooks x p v) :
 v.operating.federal.canDeduct=v.federalLimits.claim ∧
 debited v.operating.federal.use=min v.federalLimits.modifiedIncomeForUse x.federal.remaining ∧
 v.operating.california.canDeduct=min (capacityCA (claimC x p)) (balance x.california) := by
 rw [ok.2.2.2.1]
 have all : x.california.filter (fun _=>true)=x.california:=by simp
 simp [stockBooks,residentCA,total_use,balance,all]

def CapitalAfter (g : Gains) (f : TaxCode.Individual.Filing) (raw : Int) (left : Nat) :=
 let cap:=(-g.taxed f).toNat
 let gross:=(-(g.short+g.long)).toNat
 left+min cap (raw+cap).toNat=gross
theorem after_federal (g : Gains) (f : TaxCode.Individual.Filing) (raw : Int) :
 CapitalAfter g f raw ((g.carry f raw).short+(g.carry f raw).long).toNat := by
 have h:=loss_accounting g f raw
 dsimp only at h
 have a : 0≤(g.carry f raw).short:=by unfold Gains.carry;exact Int.le_max_left ..
 have b : 0≤(g.carry f raw).long:=by unfold Gains.carry;exact Int.le_max_left ..
 unfold CapitalAfter;omega
theorem after_state (g : Gains) (f : TaxCode.Individual.Filing) (raw : Int) :
 CapitalAfter g f raw (History.stateLoss f ⟨g.short+g.long,raw⟩) := by
 have nonneg:lossLimit f≥0:=by unfold lossLimit; split <;> omega
 simp only [CapitalAfter,History.stateLoss,Gains.taxed];omega
theorem same_asset_different_balances (x : StocksAndNOL) (p : Personal.Output) (v : StockBooks)
  (ok : ReportedBooks x p v) :
 let us:=v.remainingCapital.federal
 CapitalAfter x.market x.filing ((claimF x p).taxableBefore172And199AAnd250-v.operating.federal.canDeduct)
   (us.short+us.long).toNat ∧
 CapitalAfter x.market x.filing ((claimC x p).raw-v.operating.california.canDeduct)
   v.remainingCapital.california := by
 obtain ⟨_,_,_,_,_,_,k,n⟩:=ok
 simp only [matched,Bool.and_eq_true,beq_iff_eq] at k
 rw [←k.1.1,←k.1.2,n]
 exact ⟨after_federal _ _ _,after_state _ _ _⟩
theorem negative_means_unspent (g : Gains) (f : TaxCode.Individual.Filing) (raw : Int) (left : Nat)
   (law : CapitalAfter g f raw left) :
 (raw≤g.taxed f → left=(-(g.short+g.long)).toNat) ∧
 (raw≥0 → left=(-(g.short+g.long)).toNat-(-g.taxed f).toNat) := by
 unfold CapitalAfter at law; omega
end TaxLaw.CarryLaw

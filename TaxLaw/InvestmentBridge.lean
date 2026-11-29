import TaxLaw.ShareLimitsOn1040
namespace TaxLaw.StockExclusionLaw
open Lean
theorem earlier_periods (p : Portfolio) (r : SaleReturn) (h : sold p=.ok r)
    (s : QSBS.Stock) (mem : s∈lots p.stocks) :
    qualified true s=some true ∧ s.priorUsed=p.stocks.first.priorUsed ∧
    s.issued.stamp+50000 < s.sold.stamp ∧ classOf s=classOf p.stocks.first ∧
    percentage true (interval s)=some (table true (interval s)) := by
 have o:=((sale_effect p r).mp h).2.1.2.1 (by decide)
 simp only [oneRate,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at o
 have c:=o.2 s mem
 rw [rates_by_anniversary]
 simp only [eq_self,and_true];grind

def InvestmentLaw (p : Portfolio) (r : SaleReturn) :=
 let us:=r.owner.federal.line
 let ca:=r.owner.california
 let assessed:=r.us.special28+r.us.other
 ca.worldAGI-us.agi=r.us.excluded ∧ us.agi=(p.wages:Int)+assessed ∧
 ca.worldAGI=(p.wages:Int)+profits p.stocks ∧
 investment (simple8960 p.wages assessed)=(assessed,us.niit) ∧
 r.owner.events.stock.amtPreference=r.us.form6251Line2h ∧
 r.owner.federal.audit.reg28=r.us.special28 ∧
 r.owner.netTax=us.netTax+ca.netTax
theorem both_returns (p : Portfolio) (r : SaleReturn) (h : sold p=.ok r) : InvestmentLaw p r := by
 obtain ⟨_,u,c,ok,g⟩:=(sale_effect ..).mp h
 have gain := u.2.2.2.1
 have state : r.ca.other=profits p.stocks:=by rw [c.2.2.1];rfl
 simp only [comparisons,checked,beq_iff_eq,Bool.and_eq_true] at g
 obtain ⟨⟨⟨⟨⟨⟨agi,cal⟩,due⟩,parts⟩,_⟩,special⟩,_⟩:=g
 have pref := congrArg Parts.form6251Line2h parts
 obtain ⟨x,_,e⟩:=Personal.selected_return _ _ ok
 have sum := Personal.net_balance {worker p.wages with smallStock:=some (totalForReturn p.stocks)} x
 rw [e] at sum
 dsimp [InvestmentLaw]
 refine ⟨?_,?_,?_,?_,pref,special,sum⟩
 · omega
 · omega
 · omega
 · rw [Nat.add_comm,investment_only] at due
   rw [investment_only];simp only [due]

def netOfStock (y : Nat) (added : Bool) := (sold (holder y added)).toOption.map fun r=>
 let u:=r.owner.federal.line
 let c:=r.owner.california
 (u.agi,c.worldAGI,u.amt,u.niit,u.netTax,c.exemptionCredit,c.netTax)
set_option synthInstance.maxSize 20000 in
set_option maxHeartbeats 6800000 in
set_option maxRecDepth 41000 in
theorem even_same_state_income :
 netOfStock 2016 true=some (570000,1370000,0,14060,104970,0,152288) ∧
 netOfStock 2016 false=some (170000,1370000,0,0,29867,153,152135) ∧
 netOfStock 2010 true=some (770000,1370000,14761,21660,183761,0,152288) ∧
 netOfStock 2006 true=some (970000,1370000,22513,29260,255113,0,152288) := by decide +kernel
end TaxLaw.StockExclusionLaw

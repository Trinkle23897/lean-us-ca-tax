import TaxLaw.SharesOfOneIssuer
import TaxLaw.GainsLedger
namespace TaxLaw.StockExclusionLaw
open Lean
open QSBS (Stock)
/-- Each lot has already been tested under the facts of its issue.
    When all percentages and AMT classes agree, one calculation in
    the annual household engine suffices. The issue and redemption
    data still describe the first lot only. -/
def totalForReturn (x : Holdings) : Stock :=
 {x.first with gain:=profits x,issueBasisForLimit:=atIssue x}
theorem preserve_issue_facts (x : Holdings) :
 qualified true (totalForReturn x)=qualified true x.first ∧
 classOf (totalForReturn x)=classOf x.first := ⟨rfl,rfl⟩
def worker (wages : Nat) :=
 let h:=Markets.pay wages
 {h with base:={h.base with federalItemize:=some false,californiaItemize:=some false}}

structure Portfolio where
 stocks : Holdings
 wages : Nat
 soleInvestmentIncomeNoLossOrOtherAdjustment : Bool
 deriving Repr,FromJson,ToJson
structure SaleReturn where
 us : Parts
 ca : Parts
 owner : Personal.Output
 deriving Repr,ToJson
def reported (p : Portfolio) :=
 Personal.calculate {worker p.wages with smallStock:=some (totalForReturn p.stocks)}
def checked (wage federal state : Nat) (r : Personal.Output) :=
 r.federal.line.agi==(wage+federal:Int) && r.california.worldAGI==(wage+state:Int) &&
 r.federal.line.niit == (investment (simple8960 wage federal)).2
def comparisons (p : Portfolio) (u c : Parts) (r : Personal.Output) :=
 checked p.wages (u.other+u.special28) c.other r &&
   withStock p.stocks r.events.stock == u && r.events.stock.stateGain == c.other &&
   r.federal.audit.reg28==(u.special28:Int) && r.federal.audit.amt28==(u.special28:Int)
def sold (p : Portfolio) : Except String SaleReturn := do
 if !p.soleInvestmentIncomeNoLossOrOtherAdjustment then throw "Confirm the single resident stock and wage scope."
 let some u:=annual false p.stocks | throw "Verify all original cash lots, dates, issuer history, redemption periods and the same exclusion rate."
 let c:=part true p.stocks
 let r ← reported p
 if !comparisons p u c r then throw "Reconcile the stock, 28 percent, Form 6251, and NIIT worksheets."
 return ⟨u,c,r⟩
def SaleDecision (p : Portfolio) (r : SaleReturn) :=
 p.soleInvestmentIncomeNoLossOrOtherAdjustment ∧
 Account false p.stocks r.us ∧ Account true p.stocks r.ca ∧
 reported p=.ok r.owner ∧ comparisons p r.us r.ca r.owner
theorem sale_effect (p : Portfolio) (r : SaleReturn) :
 sold p=.ok r ↔ SaleDecision p r := by
 constructor
 · intro h
   simp only [sold] at h
   cases s:p.soleInvestmentIncomeNoLossOrOtherAdjustment <;>simp [s] at h
   · cases h
   cases t:annual false p.stocks <;>simp [t] at h
   rename_i u
   cases f:reported p <;>simp only [f,Bind.bind,Except.bind] at h
   · cases h
   split at h
   · cases h
   cases h
   exact ⟨s,(one_annual_limit ..).mp t,(one_annual_limit ..).mp (independent_ca _ _ t).1,f,by grind⟩
 · rintro ⟨a,u,c,h,g⟩
   rw [c.2.2.1] at g
   simp only [sold,a,Bool.not_true,Bool.false_eq_true,↓reduceIte,(one_annual_limit ..).mpr u,
      h,Bind.bind,Except.bind,g]
   rw [←c.2.2.1];rfl

def holder (year : Nat) (later : Bool) : Portfolio := ⟨twoLots year later,170000,true⟩
def proceedsTable (y : Nat) (b : Bool) :=
 (sold (holder y b)).map fun r=>
  let p:=r.owner.federal.line
  (r.us,p.regularTax,p.amt,p.niit,p.netTax,r.owner.california.behavioralHealthTax,r.owner.california.netTax,r.owner.netTax)
end TaxLaw.StockExclusionLaw

import TaxLaw.FourSecuritiesBooks
namespace TaxLaw.ReplacementLaw
open Lean
structure Portfolio where
  withoutTradesOrPriorCarry : Personal.Input
  security : Sequence
 deriving Repr,ToJson,FromJson
structure AccountTax where
  statements : Markets.Four Tape
  owner : Personal.Output
 deriving Repr,ToJson
def totalsFor (p : Portfolio) (t : Tape) :=
 let h:=p.withoutTradesOrPriorCarry.base.household
 let g:=(gains t).capital
 Capital.Gains.mk (h.shortTermGains+g.short) (h.longTermGains+g.long)
def reported (v : Personal.Output) : Markets.Four Capital.Gains :=
 ⟨v.events.amounts.regular,v.events.amounts.alternative,v.events.stateAmounts.regular,v.events.stateAmounts.alternative⟩
def netSales (p : Portfolio) (z : Markets.Four Tape) :=
 Markets.passive p.withoutTradesOrPriorCarry (z.map gains)
def sufficient (p : Portfolio) := p.withoutTradesOrPriorCarry.prior2024?.isNone &&
 surveyed false p.security && (fourLedgers p.security).all exactTotals
def sharesOnReturns (p : Portfolio) : Except String AccountTax := do
 if !sufficient p then
   throw "Review the complete acquisition history, retained purchases, order, IRA facts and each character's reportable whole dollars. Prior carry not supported here."
 let z:=fourLedgers p.security
 let y ← netSales p z
 if reported y != z.map (totalsFor p) || y.netTax != y.federal.line.netTax+y.california.netTax then
   throw "Market amounts differ from both regular and AMT books. Review other market inputs."
 return ⟨z,y⟩
def Balances (p : Portfolio) (r : AccountTax) :=
 p.withoutTradesOrPriorCarry.prior2024?.isNone ∧ SoundBooks false p.security r.statements ∧
 r.statements.all exactTotals ∧ netSales p r.statements=.ok r.owner ∧
 reported r.owner=r.statements.map (totalsFor p) ∧
 r.owner.netTax=r.owner.federal.line.netTax+r.owner.california.netTax
theorem accounts_separate (p : Portfolio) (v : AccountTax) :
 sharesOnReturns p=.ok v ↔ Balances p v := by
  constructor
  · intro k
    unfold sharesOnReturns at k
    dsimp only at k
    split at k
    · cases k
    rename_i ok
    have t : sufficient p=true:= by cases a:sufficient p <;>simp_all
    simp only [sufficient,Bool.and_eq_true] at t
    cases w:netSales p (fourLedgers p.security) <;>
       simp only [w,Bind.bind,Except.bind] at k
    · cases k
    rename_i y
    split at k
    · cases k
    rename_i r
    cases k
    have h:= (no_share_consumed_twice false p.security _).mp (ite_eq_left (t.1.2))
    refine ⟨t.1.1,h,t.2,w,?_,?_⟩ <;>grind
  · rcases v with ⟨z,y⟩
    rintro ⟨t,h,j,k,e,g⟩
    dsimp only at t h j k e g
    obtain ⟨s,rfl,_⟩:=h
    have a:sufficient p:=by simp only [sufficient,t,s,j,Bool.true_and]
    simp only [sharesOnReturns,a,Bool.not_true,Bool.false_eq_true,↓reduceIte,k,Bind.bind,Except.bind]
    simp [e,g];rfl

def sharesOn (day : Nat) (ira := false) : Portfolio :=
 let p:=StockExclusionLaw.worker 225000
 ⟨{p with base:={p.base with household:={p.base.household with longTermGains:=20000}}},stocks day ira⟩
def tradingResult (p : Portfolio) :=
 (sharesOnReturns p).toOption.map fun q=>
 let a:=q.owner
 let pairsOf:=fun (b : Tape)=>b.row.map (fun x=>Trade.matched x.2.2.replacements)
 (pairsOf q.statements.federal,pairsOf q.statements.california,(reported a).federal,(reported a).california,
    a.federal.line.niit,a.federal.line.netTax,a.california.netTax)
set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 60000 in
set_option maxHeartbeats 7800000 in
theorem first_or_second_sale :
 tradingResult (sharesOn 8)=some ([200,50],[0,250],⟨0,15000⟩,⟨2000,18750⟩,570,47068,18610) ∧
 tradingResult (sharesOn 9)=some ([0,250],[0,250],⟨-12000,19000⟩,⟨2000,18750⟩,266,45564,18610) ∧
 tradingResult (sharesOn 16)=some ([0,0],[0,0],⟨-12000,14000⟩,⟨2000,12500⟩,76,44624,18028) := by decide +kernel
end TaxLaw.ReplacementLaw

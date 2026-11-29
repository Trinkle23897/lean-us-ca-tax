import TaxLaw.ReturnImposition
namespace TaxLaw.Assess
open Lean
open Personal TaxCode.Individual TaxCode.Forms.ScheduleD

def originalSheet (x : Personal.Input) (p : Prepared) (it : Bool) : Inputs :=
  let l := (p.opening.map History.Opening.losses).getD {}
  schedule (withScheduleCQbi p.h) (federal x p it).line.taxableIncome
     x.classes (p.events.stock.rate28 - l.federal.long.toNat) p.events.amounts.regular
def OrdinaryEntry (x : Personal.Input) (p : Prepared) (it : Bool) :=
   let i := originalSheet x p it
   x.child = none ∧ p.events.parentTax = 0 ∧ p.events.investmentLoan? = none ∧
    p.events.excludedWages = 0 ∧ i.r28 = 0 ∧ i.u1250 = 0 ∧ i.qd = 0 ∧ i.ncg0 ≤ 0
theorem plain_income (x : Personal.Input) (p : Prepared) (it : Bool)
   (no : OrdinaryEntry x p it) :
   let t := (federal x p it).line
   t.regularTax = C.line16Tax p.h.filing t.taxableIncome := by
   let i := originalSheet x p it
   let h := withScheduleCQbi p.h
   have s : i.filing = p.h.filing := by
      change h.filing = p.h.filing;unfold h withScheduleCQbi; split <;> rfl
   have amount : (federal x p it).line.regularTax = (match x.child with
      | some k => Family.childTax k.us h.filing i.ti it
      | none => Foreign.regular p.events.excludedWages
           ((p.events.investmentLoan?.map fun m => Interest.afterElection i m.us.election).getD i)) +
         (p.events.parentTax : Int) := rfl
   obtain ⟨a,b,c,d,t,u,q,n⟩ := no
   change i.r28 = 0 at t
   change i.u1250 = 0 at u
   change i.qd = 0 at q
   have g : max 0 i.ncg0 = 0 := by change i.ncg0 ≤ 0 at n;omega
   change _ = C.line16Tax _ i.ti
   rw [amount,a,b,c,d,←s]
   simp [Foreign.regular,Capital.regular,C.regularTax,w10,w6,w9,w7,w2,t,u,q,g]

def personalRateCodes := Code.usTable :: stateReturnCodes
def JointOrdinary (x : Personal.Input) (p : Prepared) (it : Bool) (r : Personal.Output) :=
    let u := r.federal.line
    Gives .usTable (.table ⟨x.tableContext,p.h.filing,u.taxableIncome,it,false⟩)
             (.table (.assigned "US:1" (some u.regularTax))) ∧
    LineRules p.stateHousehold.filing p.state.residence r.california ∧
    r.netTax = u.netTax+r.california.netTax
theorem both_schedules (x : Personal.Input) (p : Prepared) (it : Bool)
    (facts : OrdinaryEntry x p it) (ctx : x.tableContext = {})
    (lower : 0 ≤ (federal x p it).line.taxableIncome) (upper : (federal x p it).line.taxableIncome < 100000)
    (plain : p.state.child = none) (own : p.state.parent3803 = []) :
    JointOrdinary x p it (finish x p (federal x p it)) := by
   let tax := federal x p it
   refine ⟨?_,?_,rfl⟩
   · rw [accepted]
     refine ⟨_,?_,rfl⟩
     change TaxTableRule false ⟨x.tableContext,p.h.filing,tax.line.taxableIncome,it,false⟩
       (.assigned "US:1" (some tax.line.regularTax))
     simp [tax,TaxTableRule,StatutoryBar,AnnualUse,ctx,lower,upper,TableReading.published,
           Printed.federal _ _ lower upper,plain_income x p it facts]
   · exact on_return_lines p.stateHousehold p.state tax.line.agi tax.line.taxableSocialSecurity
         x.base.californiaItemize plain own
end TaxLaw.Assess

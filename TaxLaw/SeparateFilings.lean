import TaxLaw.JointParents
namespace TaxLaw.ChildRates
open Lean
open TaxCode.Individual

-- State 3800 uses ordinary rates on *all* three classes. Use
-- the actual California parent base and the dependent AMT limit.
def child540 (x : Returns) (pti : Nat) : California.StateLine :=
  let n := x.items.total
  let h : Household :=
    {filing := .single, head := {age := x.attainedAge}, canBeClaimedAsDependent := true,
     ordinaryDividends := x.items.qualifiedDividends, qualifiedDividends := x.items.qualifiedDividends,
     longTermGains := x.items.capitalGainDistributions, taxableInterest := x.items.interestOtherOrdinaryDividends}
  let k : California.ChildTax := ⟨n,0,0,.mfj,pti,(California.regularTax .mfj pti).toNat⟩
  let f := {California.Examples.resident 0 with
    child := if n > 2700 then some k else none, preferences := {limitedChildEarnings := some 0}}
  California.individual h f n 0 (some false)

structure Taxes where
  usParentAGI : Int
  caParentAGI : Int
  changeOnScheduleCA : Int
  federalIncomeOn8814 : Items
  federalIncomeOn8615 : Items
  extraOn8814 : Nat
  extraOn3803 : Int
  parentFederal : Int
  parentCalifornia : Int
  childFederal : Option Nat
  childCalifornia : Option Int
  childCaliforniaAMT : Option Int
  total : Int
  deriving ToJson, Repr, DecidableEq

def assess (x : Returns) (p : Personal.Output) : Taxes :=
  let line := p.federal.line
  let ca := p.california
  let r := share8615 x.items x.attainedAge x.fullTimeStudent line.taxableIncome.toNat
  let u := if x.on8814 then none else some (Taxable.allocation r)
  let c := if x.on3803 then none else some (child540 x ca.worldTaxable.toNat)
  let cTax := c.map California.StateLine.netTax
  let cExtra := if x.on3803 then ((California.parentElection x.items.total).map Prod.snd).getD 0 else 0
  ⟨line.agi,ca.worldAGI,scheduleCA x,onParent x, if x.on8814 then ⟨0,0,0⟩ else pool x.items,
    p.events.parentTax,cExtra,line.netTax,ca.netTax,u,cTax,c.map California.StateLine.amt,
    line.netTax + ca.netTax + (u.getD 0 : Nat) + cTax.getD 0⟩

-- Three obligations checked for every computed result. Compare
-- the propagated AGIs, as well as checking the original election.
def agrees (x : Returns) (p : Personal.Output) :=
  p.federal.line.agi == (x.parentWages + (onParent x).total : Nat) &&
    p.california.worldAGI == (x.parentWages + stateTotal x : Nat) &&
    p.federal.audit.actcComparison.resolved (parentInput x).elections.childPolicy

def returns (x : Returns) : Except String Taxes := do
  if !allowed x then
    throw "Check the single dependent, ordinary joint parents, election thresholds, payments and common investment amounts"
  let i := parentInput x
  let p := prepared x (← Personal.prepare i)
  let result := Personal.compute i p
  if !agrees x result then throw "The two AGI columns or the child's refundable credit need review"
  California.checkState p.stateHousehold p.state i.base.californiaItemize result.california
  return assess x result

theorem pay_once (x : Returns) (p : Personal.Output) :
    let bill := assess x p
    (bill.childFederal = none ↔ x.on8814) ∧ (bill.childCalifornia = none ↔ x.on3803) ∧
    bill.total = bill.parentFederal + bill.parentCalifornia +
      (bill.childFederal.getD 0 : Nat) + bill.childCalifornia.getD 0 := by
  cases u : x.on8814 <;> cases c : x.on3803 <;> simp [assess,u,c]

theorem separate_returns (x : Returns) (r : Taxes) (valid : returns x = .ok r) :
    allowed x ∧ ∃ parent : Personal.Output, agrees x parent = true ∧ r = assess x parent := by
  unfold returns at valid
  by_cases h : allowed x = true
  · refine ⟨h,?_⟩
    cases z : Personal.prepare (parentInput x) with
    | error err => simp [h,z,Except.bind,Bind.bind] at valid
    | ok initial =>
      let p := prepared x initial
      let a := Personal.compute (parentInput x) p
      by_cases test : agrees x a = true
      · refine ⟨a,test,?_⟩
        cases chk : California.checkState p.stateHousehold p.state (parentInput x).base.californiaItemize a.california <;>
          simp [h,z,Bind.bind,Except.bind,← show p = prepared x initial from rfl,
            ← show a = Personal.compute (parentInput x) p from rfl,test,chk] at valid
        exact Except.ok.inj valid.symm
      · simp [h,z,Bind.bind,Except.bind,← show p = prepared x initial from rfl,
            ← show a = Personal.compute (parentInput x) p from rfl,test,throw,throwThe,MonadExceptOf.throw] at valid
  · simp [h,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at valid

theorem both_ledgers (x : Returns) (r : Taxes) (valid : returns x = .ok r) :
    r.caParentAGI = r.usParentAGI + r.changeOnScheduleCA ∧
    (r.childFederal = none ↔ (Taxable.elect false (x.kid false)).isSome) ∧
    (r.childCalifornia = none ↔ (Taxable.elect true (x.kid true)).isSome) ∧
    r.total = r.parentFederal + r.parentCalifornia + (r.childFederal.getD 0 : Nat) + r.childCalifornia.getD 0 := by
  obtain ⟨ok,p,h,rfl⟩ := separate_returns x r valid
  rw [election_obligation x ok false,election_obligation x ok true]
  refine ⟨?_,pay_once x p⟩
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h
  simp only [assess,scheduleCA]
  omega

def mix (u c : Bool) : Returns := ⟨124000,12,false,⟨2500,6000,3500⟩,u,c,false,false,true,true⟩
def interestOnly (n : Nat) (e : Bool) : Returns := {mix e e with items := ⟨n,0,0⟩}
end TaxLaw.ChildRates

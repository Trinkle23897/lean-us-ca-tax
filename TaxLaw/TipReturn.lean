import TaxLaw.TipCalifornia
namespace TaxLaw.SoleTips
open Lean
open TaxCode.Individual

open Personal

def magi (q : Trade) (p : Prepared) :=
  (agiSteps (seed q) (withScheduleCQbi p.h)).agi

structure Joint where
  profitBeforeHalfSE : Int
  selfEmploymentAdjustment : Int
  tipsAfterBusinessLimit : Nat
  deduction224 : Int
  qbiAfterTips : Int
  owner : Output
  deriving Repr, ToJson

def entry (q : Trade) (p : Prepared) (r : Output) :=
  let n := tips224 q p (magi q p)
  Joint.mk (profit q) (partOfSE q p) (approved q p) n (net q p-n) r

def file (q : Trade) : Except String Joint := do
  if !usable q then
    throw "One nonnegative Schedule C, single/HOH or joint couple with one operator. Remove duplicate receipts, business, tips, QBI and AMT entries."
  let p ← prepare (seed q)
  let m := magi q p
  let y ← Personal.calculate (claim q p m)
  let answer := entry q p y
  if answer.qbiAfterTips < 0 || y.federal.line.agi != m then
    throw "Reconcile business deductions and modified AGI."
  return answer

theorem accepted (q : Trade) (j : Joint) (ok : file q = .ok j) :
    usable q ∧ ∃ p r, prepare (seed q) = .ok p ∧
      Personal.calculate (claim q p (magi q p)) = .ok r ∧
      j = entry q p r ∧ r.federal.line.agi = magi q p ∧ j.qbiAfterTips ≥ 0 := by
  unfold file at ok
  split at ok <;> try contradiction
  rename_i ready
  cases s : prepare (seed q) <;> simp only [s,Bind.bind,Except.bind] at ok <;> try contradiction
  rename_i p
  cases c : Personal.calculate (claim q p (magi q p)) <;> simp only [c] at ok <;> try contradiction
  rename_i r
  split at ok <;> try contradiction
  have e : j = entry q p r := (Except.ok.inj ok).symm
  refine ⟨?_,p,r,?_,c,e,?_⟩ <;> grind

theorem reconciled (q : Trade) (j : Joint) (ok : file q = .ok j) :
    j.qbiAfterTips + j.deduction224 + j.selfEmploymentAdjustment + q.scheduleCExpenses = gross q ∧
    (0 ≤ j.deduction224 ∧ j.deduction224 ≤ 25000) ∧
    j.owner.netTax = j.owner.federal.line.netTax + j.owner.california.netTax := by
  obtain ⟨_,p,r,_,c,rfl,_,_⟩ := accepted q j ok
  have t := within_net q p (magi q p)
  obtain ⟨p',_,e,_⟩ := final_worksheets _ r c
  constructor
  · simp only [entry,net,profit]; omega
  constructor
  · simp only [entry]; omega
  · change r.netTax = r.federal.line.netTax + r.california.netTax
    rw [←e]
    rfl

def driver (wages tips sales cost : Nat) (voluntary : Bool) : Trade :=
  let x := Cases.baseline
  let c := { x with base := {x.base with household := {x.base.household with wages}}}
  let t := {ExtraPay.server tips with code := 802,voluntaryNegotiationFreeChosenByPayor := voluntary}
  ⟨c,false,sales,[t],cost,true,true,0,[]⟩

def married (spouse : Bool) : Trade :=
  let x := Cases.operator .first 0
  {driver 0 18000 51000 9000 true with before := {x with selfEmployment? := none},operatorIsSpouse := spouse}
end TaxLaw.SoleTips

import TaxLaw.PteTaxRoom
namespace TaxLaw.PteLedger
open Lean
open Quoted
open Personal
def adjusted (r : Personal.Output) (claim : Nat) : Personal.Output :=
  let s := amend r.california claim
  {r with california := s, netTax := r.federal.line.netTax + s.netTax}

-- The direct-owner case below has no other transitions to recompute.
theorem joint_recomputed (x : Input) (p : Prepared) (fed : Federal) (claim : Nat)
    (fixed : p.opening = none) :
    finish x {p with state := replacePte p.state claim} fed =
      adjusted (finish x p fed) claim := by
  have home : ({p with state := replacePte p.state claim} : Prepared).stateHousehold =
      p.stateHousehold := rfl
  simp only [finish,adjusted,return_recomputed,home]
  simp only [fixed,Option.map_none]
  generalize California.individual p.stateHousehold p.state fed.line.agi
             fed.line.taxableSocialSecurity x.base.californiaItemize = t
  rfl

structure Joint where
  account : Statement
  income : Personal.Output
  deriving ToJson,Repr

def roomOn540 (r : Personal.Output) := room r.california.creditsUsed

def personal (s : Status) (cs : List Lot) (r : Personal.Output) : Except String Joint := do
  if roomOn540 r < 0 || r.transition?.isSome then throw "Check income transitions and available tax"
  let q ← forward ⟨s,2025,(roomOn540 r).toNat,cs⟩
  return ⟨q,adjusted r q.eligibleAmount⟩

theorem applied_once (s : Status) (cs : List Lot) (r : Personal.Output) (z : Joint)
    (ok : personal s cs r = .ok z) :
    z.income = adjusted r z.account.eligibleAmount ∧
    z.account.applied + z.account.lapsed + total Lot.available z.account.carry = total Lot.available cs ∧
    z.income.california.creditsUsed.pte = z.account.applied ∧ z.income.federal = r.federal ∧
    z.income.netTax + z.account.applied =
      r.federal.line.netTax+r.california.netTax+r.california.creditsUsed.pte := by
  unfold personal at ok
  simp only [forward] at ok
  split at ok <;> try contradiction
  rename_i check
  split at ok <;> try contradiction
  cases ok
  let q := Window.mk s 2025 (roomOn540 r).toNat cs
  have h := closing q
  have m : (adjusted r (statement q).eligibleAmount).california.creditsUsed.pte =
      (statement q).applied := by
    change min (roomOn540 r) ((statement q).eligibleAmount : Int) = ↑(statement q).applied
    rw [h.1]
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at check
    rw [show q.taxAtTurn = (roomOn540 r).toNat from rfl]
    omega
  refine ⟨rfl,h.2.2,m,rfl,?_⟩
  have n := (cannot_offset_surtax r.california (statement q).eligibleAmount).2.2.2
  change (amend _ _).creditsUsed.pte = _ at m
  change r.federal.line.netTax+(amend r.california (statement q).eligibleAmount).netTax+
    (statement q).applied = _
  rw [←m,Int.add_assoc,n,←Int.add_assoc]
end TaxLaw.PteLedger

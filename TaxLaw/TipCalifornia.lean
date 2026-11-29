import TaxLaw.TipAccounting
namespace TaxLaw.SoleTips
open Lean
open TaxCode.Individual

open Personal

set_option maxHeartbeats 3000000 in
private theorem claim_state (x : Input) (p : Prepared) (a b : Federal) (q : Nat)
    (agi : a.line.agi = b.line.agi) (ss : a.line.taxableSocialSecurity = b.line.taxableSocialSecurity) :
    (finish x (recordTip p q) a).california = (finish x p b).california := by
  simp only [finish,agi,ss]
  rfl

theorem no_state_deduction (q : Trade) (p : Prepared) (m : Int) (i j : Bool) :
    let x := claim q p m
    let t := recordTip p (approved q p)
    let a := federal x t i
    let b := federal (seed q) p j
    let us := finish x t a
    let old := finish (seed q) p b
    us.california = old.california ∧ us.netTax-old.netTax = a.line.netTax-b.line.netTax := by
  intro x t a b us old
  have both := no_agi_adjustment q p m i j
  have same : us.california = old.california :=
    claim_state (seed q) p a b (approved q p) both.1 both.2.1
  have x1 : us.netTax = a.line.netTax+us.california.netTax := rfl
  have x2 : old.netTax = b.line.netTax+old.california.netTax := rfl
  exact ⟨same,by rw [x1,x2,same]; omega⟩
end TaxLaw.SoleTips

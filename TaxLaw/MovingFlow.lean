import TaxLaw.Relocation

namespace TaxLaw.Relocate
open Lean

structure Claim where
  person : Personal.Input
  move : Move
  /-- Ordinary Form 3913 amounts. Exclude in-kind government benefits
      and allowances already exempt. Federal wages are final W-2 box 1. -/
  timelyRelatedMoveOnlyEligibleCostsAndFinalWagesConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Both where
  federal : Result
  california : Result
  caAdjustment : Int
  owner : Personal.Output
  deriving Repr, ToJson

def adjust (u c : Result) : Int := c.wages - (u.wages : Int) + u.deducted - c.deducted

theorem adjustments_cancel (x : Move) (e : allowed true x = allowed false x) :
    adjust (result false x) (result true x) = 0 := by simp [adjust,result,e]

def claimant (p : Claim) : Except String Both := do
  let x := p.move
  let r := p.person
  let h := r.base.household
  let s := r.base.california
  let u := result false x
  let c := result true x
  if !p.timelyRelatedMoveOnlyEligibleCostsAndFinalWagesConfirmed || !clean x ||
      (x.spouseOnJointReturn.isSome && h.filing != .mfj) || r.child.isSome || Personal.has2555 r ||
      h.seIncome != 0 || r.selfEmployment?.isSome || h.otherIncome != 0 || u.wages > h.wages ||
      s.residence.source?.isSome || s.claims.earned.isSome ||
      s.adjustments.otherAdditions+s.adjustments.otherSubtractions != 0 then
    throw "Verify distance, full-time weeks, permissible travel/storage, reimbursement and full-year residence"
  let change := adjust u c
  let y ← Personal.calculate {r with base := {r.base with
    household := {h with otherIncome := -(u.deducted:Int)},
    california := {s with adjustments := Personal.supportAdjustment s.adjustments change}}}
  return ⟨u,c,change,y⟩

def relocation (distance : Nat) (orders : Bool := false) (weeks : Nat := 39) : Claim :=
  let m := Move.mk (if orders then .activeDutyPCS else .newWork) false true 3 distance
    (.employee weeks) none false 4000 500 500 1000 1000
  let b := Cases.baseline
  let h := {b.base.household with wages := 99000+(result false m).wages}
  ⟨{b with base := {b.base with household := h}},m,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem distance_example :
    let f := fun n army weeks => (claimant (relocation n army weeks)).toOption.map
      (fun z => (z.owner.federal.line.agi,z.owner.california.worldAGI))
    f 53 false 39 = some (100000,95000) ∧ f 52 false 39 = some (100000,100000) ∧
    f 53 false 38 = f 52 false 39 ∧ f 52 true 0 = some (95000,95000) := by decide +kernel

end TaxLaw.Relocate

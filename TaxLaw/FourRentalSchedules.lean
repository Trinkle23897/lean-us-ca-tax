import TaxLaw.BarrierRules
namespace TaxLaw.BarrierLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
def barriers : List Code :=
 [.risk,.passive,.stateRent,.stateRisk,.stateFirm,.services,.caPurpose,.deal,.subK,.away,.payroll]
def PoolProved (ca : Bool) (a : Portfolio) (v : Used) :=
 let k:Code:=if ca then .stateRent else .passive
 Balanced ca a v ∧ Gives k (.grouped a) (.grouped v) ∧ ∀ r∈v.rows,
   ∃ p∈a.places, Gives .risk (.ledger p.owner) (.ledger r.limits) ∧
       Gives k (.one p) (.one r) ∧ (ca → r.stillPassive)
theorem each_limit_applied (ca : Bool) (a : Portfolio) :
 PoolProved ca a (pooling ca a) := by
 refine ⟨(entire_pool ..).mp rfl,?_,?_⟩
 · cases ca <;>rw [entered] <;>rfl
 intro z h
 change z∈a.places.map _ at h
 obtain ⟨p,m,rfl⟩:=List.mem_map.mp h
 have q:=(prior_then_pool ca p _).mp rfl
 refine ⟨p,m,?_,?_,?_⟩
 · rw [q.1,entered];rfl
 · cases ca <;>rw [entered] <;>rfl
 · intro c
   simp [rentalLine,Passive.isPassive,c]
def PostedLosses (x : Landlords) (v : LandlordYear) :=
 BothSchedules x v ∧
 PoolProved false (toPool x false false) v.federal ∧ PoolProved true (toPool x true false) v.state ∧
 PoolProved false (toPool x false true) v.federalMinimum ∧
 PoolProved true (toPool x true (decide (x.receiptsForCAExclusion≥1000000))) v.stateMinimum ∧
 v.owner.california.worldAGI-v.owner.federal.line.agi=v.state.entersReturn-v.federal.entersReturn ∧
 v.federal.line6=v.state.line6 ∧ v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
theorem throughFourPools (x : Landlords) (v : LandlordYear) (ok : fileRent x=.ok v) : PostedLosses x v := by
 have t:=(file_with_old_rents ..).mp ok
 obtain ⟨_,_,f,c,a,b,_,_,m⟩:=(file_with_old_rents ..).mp ok
 simp only [postedToSchedules,Bool.and_eq_true,beq_iff_eq] at m
 refine ⟨t,?_,?_,?_,?_,by omega,?_,m.2⟩
 · rw [f];apply each_limit_applied
 · rw [c];apply each_limit_applied
 · rw [a];apply each_limit_applied
 · rw [b];apply each_limit_applied
 · rw [f,c];rfl
end TaxLaw.BarrierLaw

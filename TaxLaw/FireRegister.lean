import TaxLaw.ExcludedRules
namespace TaxLaw.ExclusionLaw
open Lean
set_option maxHeartbeats 1600000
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

open Disaster
def forRoute (co : Bool) (r : Route) : Code :=
 match co,r with
 | false,.trust => .fireTrust
 | true,.trust => .fireTrustFirm
 | false,.edison => .fireEdison
 | true,.edison => .fireEdisonFirm
 | false,.kincade => .fireKincade
 | true,.kincade => .fireKincadeFirm
 | false,.zogg => .fireZogg
 | true,.zogg => .fireZoggFirm
 | false,.general => .fireGeneral
 | true,.general => .fireGeneralFirm
theorem letters_registered (co : Bool) (r : Route) (p : Claim) :
 Gives (forRoute co r) (.settlement p) (.settlement (letter co r p)) := by
 rw [entered]
 cases co <;> cases r <;> rfl

def LinkedFire (s : Settlement) (v : ReturnResult) : Prop :=
 DisasterYear s.wildfirePayment ⟨.publicLaw118_148,v.excludedFederal⟩ ∧
 Gives .earlierFire (.adopts s.wildfirePayment) (.adopts true) ∧
 (∀ r, Gives (forRoute false r) (.settlement s.statePayment) (.settlement (letter false r s.statePayment)) ∧
        (r ∈ v.possibleStateSections ↔ Requirements false r s.statePayment) ∧
        (r ∈ v.possibleStateSections → v.excludedState=s.statePayment.amount)) ∧
 v.excludedState ≤ s.statePayment.amount ∧
 (affectedReturn s).base.household.otherIncome + v.stateAdjustment =
    (s.statePayment.amount : Int)-v.excludedState ∧
 v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
theorem linked_fire (s : Settlement) (v : ReturnResult) (h : includePayment s=.ok v) :
 LinkedFire s v := by
 obtain ⟨y,_,same,recOk,p,_,f,_,c,list,diff⟩ := fire_facts s v h
 have a := (correct_vintage _ y).1
 obtain ⟨k,_,g⟩ := Personal.selected_return _ _ p
 refine ⟨(changing_authority _ _).mp ?_,?_,?_,?_,?_,g ▸ Personal.net_balance _ k⟩
 · simp [wildfireExclusion,recOk,a,f]
 · rw [entered]
   change some (Reply.adopts (declined s.wildfirePayment)) = some (Reply.adopts true)
   simp [declined,a]
 · intro r
   rw [list,c]
   exact ⟨letters_registered false r _,all_settlement_routes false r _, only_once false _ r⟩
 · rw [c];unfold excludedCA;split <;> omega
 · change (s.wildfirePayment.gross:Int)- ↑(federalFire s.wildfirePayment) + _ = _
   omega
def disasterCodes : List Code := [.post2025,.earlierFire,.fireTrust,.fireEdison,.fireKincade,.fireZogg,.fireGeneral]
end TaxLaw.ExclusionLaw

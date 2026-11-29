import TaxLaw.WildfireReporting
namespace TaxLaw.ExclusionLaw
open Lean
open Disaster
def affectedReturn (s : Settlement) : Personal.Input :=
 let x := s.taxpayer
 let us := federalFire s.wildfirePayment
 let adjust := (us:Int)-excludedCA false s.statePayment
 let household := {x.base.household with otherIncome:=(s.wildfirePayment.gross:Int)-us}
 let state := x.base.california
 let ca := {state with adjustments:=Personal.supportAdjustment state.adjustments adjust}
 {x with base:={x.base with household:=household,california:=ca}}

def FireAudit (s : Settlement) (v : ReturnResult) : Prop :=
 let u := s.wildfirePayment
 let c := s.statePayment
 u.taxYear=2025 ∧ c.taxYear=2025 ∧ u.gross=c.amount ∧ recorded u ∧
 Personal.calculate (affectedReturn s)=.ok v.owner ∧
 v.periodAuthority=instrument u ∧ v.excludedFederal=federalFire u ∧
 v.noDoubleBenefitUpTo=v.excludedFederal ∧ v.excludedState=excludedCA false c ∧
 v.possibleStateSections=routes false c ∧
 v.stateAdjustment=(v.excludedFederal:Int)-v.excludedState
theorem fire_facts (s : Settlement) (v : ReturnResult) (h : includePayment s=.ok v) :
 FireAudit s v := by
 unfold includePayment at h
 dsimp only at h
 split at h
 · contradiction
 rename_i u
 split at h
 · contradiction
 change ((Personal.calculate (affectedReturn s)).bind _) = _ at h
 cases q : Personal.calculate (affectedReturn s) with
 | error _ => simp [Except.bind,q] at h
 | ok a =>
   simp [q,Except.bind] at h
   cases Except.ok.inj h
   simp only [FireAudit,q,and_true]
   cases d : s.wildfirePayment.declaration165iForestOrRangeFire <;> simp [d,recorded] at * <;> grind

theorem award_or_outside (co : Bool) (r : Route) (x : Claim) (v : Option Eligibility) :
 some (letter co r x)=some v ↔
   (v=none ∧ ¬Requirements co r x) ∨ ∃ a, v=some a ∧ Entitled co r x a := by
 cases v <;> simp [← applicable_letter,← grounds_for_settlement,letter]

def overlapSettlement (compensated : Nat) : Settlement :=
 let f := (wildfire true).wildfirePayment
 let us := {f with
   declaration165iForestOrRangeFire:=some ⟨2018,11,12⟩
   otherwiseCompensatedPortion:=compensated}
 ⟨Cases.baseline,us,incidentFacts .trust,true⟩
def reliefTotals (s : Settlement) := (includePayment s).toOption.map fun v =>
 (v.possibleStateSections,v.excludedFederal,v.excludedState,v.stateAdjustment,v.owner.federal.line.netTax,
      v.owner.california.netTax,v.owner.netTax)
end TaxLaw.ExclusionLaw

import TaxLaw.SchoolRegister
namespace TaxLaw.ExclusionLaw
open Lean
set_option maxHeartbeats 1600000
def AdoptionReturns (x : PlacedAndPaid) (v : ReportedPlacement) : Prop :=
 let b:=secondWorksheet x v.excludedBond
 let c:=Norms.singleAttempt x.placement
 let r:=v.finalClaims
 CoherentPlacement x v ∧
 Gives .savingsBond (.ratio (educationSheet x)) (.ratio v.excludedBond) ∧
 Gives .placementBenefit (.employee137 b)
   (.employee137 (v.usExcluded,(x.placement.currentT:Int)-v.usExcluded)) ∧
 (∀ code ∈ [Code.savingsBond,.placementBenefit,.placementCredit], Gives code (.incomeOrder (quotedAmounts v))
     (.incomeOrder ((v.line9form8815:Int),(v.worksheet137MAGI:Int),r.owner.federal.line.agi))) ∧
 r.owner.netTax = r.owner.federal.line.netTax+r.owner.california.netTax ∧
 ∃ u s, r.usByChild=[u] ∧ r.caByChild=[s] ∧
    Gives .placementCredit (.adoptionShare (r.owner.federal.line.agi.toNat,c)) (.adoptionShare u) ∧
    Gives .statePlacement (.decree c) (.decree s)

theorem linked_benefits (x : PlacedAndPaid) (v : ReportedPlacement) (h : statedPlacement x=.ok v) :
 AdoptionReturns x v := by
 have w:=independent_claims x v h
 obtain ⟨a,_,b,_,c,_,t⟩:=independent_claims x v h
 obtain ⟨u,s,total⟩:=both_claims _ _ t
 let e:=PersonalCredit.adoption23 v.finalClaims.owner.federal.line.agi.toNat (Norms.singleAttempt x.placement)
 let f:=PersonalCredit.adoptionCA (Norms.singleAttempt x.placement)
 refine ⟨w,?_,?_,?_,total,e,f,u,s,?_,?_⟩
 · rw [entered]
   exact liftRule Reply.ratio a
 · rw [entered,←b]
   rfl
 · intro code mem
   simp at mem
   rw [entered,←c]
   rcases mem with rfl|rfl|rfl <;> rfl
 · rw [entered];rfl
 · rw [entered];rfl

-- Synthetic workflows share the validated lower-level returns.
abbrev wildfireReturn := Disaster.includePayment
abbrev homeDebt := Cancellation.complete
end TaxLaw.ExclusionLaw

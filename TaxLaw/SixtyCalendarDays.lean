import TaxLaw.InvestmentBridge
import TaxLaw.ReplacementGain
namespace TaxLaw.StockExclusionLaw
open Lean
open Assets (GeneralRoll)
open California (Date)
open Roll (Replacement LotBasis)
deriving instance Repr,FromJson,ToJson for GeneralRoll, Norms.Clock

/-- Each purchase is first verified under §1012. A cost used in a
    previous §1045 election is unavailable even if only part of the
    realized gain was deferred in that election. -/
def pricesKnown (x : GeneralRoll) :=
 x.date.valid && x.gain≤x.realized && x.purchases.all fun p=>p.date.valid &&
   p.previouslyUsedCost≤p.cost && (!Roll.window x.date p.date || p.qsbsFirstSixAndRedemptions.isSome)
def claims (ca : Bool) (x : GeneralRoll) :=
 !ca && x.noncorporate && x.validElection && x.soldQSBS && x.holdingOverSixActualMonths &&
   x.similar1202RulesSatisfied && !x.ordinaryIncome
def deferred (ca : Bool) (x : GeneralRoll) :=
 if !x.date.valid || x.gain>x.realized then none
 else if !claims ca x then some 0 else
 if pricesKnown x then some (Assets.deferred x) else none

def Postponed (ca : Bool) (x : GeneralRoll) (n : Nat) :=
 x.date.valid ∧ x.gain≤x.realized ∧ n≤x.gain ∧
 (if claims ca x then pricesKnown x ∧ n+min x.gain (x.realized-Roll.costTotal x.date x.purchases)=x.gain
  else n=0)
theorem bought_after (ca : Bool) (x : GeneralRoll) (n : Nat) :
 deferred ca x=some n ↔ Postponed ca x n := by
 by_cases h:claims ca x
 · have e:x.gain≤x.realized → Assets.deferred x=Assets.delayed x:=by
     intro w
     simp only [claims,Bool.and_eq_true,Bool.not_eq_true'] at h
     simp only [Assets.deferred,Assets.participates]
     grind
   unfold deferred Postponed; simp [h]; unfold Assets.delayed Roll.postpone at e;grind
 · simp [deferred,Postponed,h];grind

def purchase (q : Bool × Date × Replacement) :=
 let a:=q.2.2
 if a.date.valid && q.2.1.valid && a.previouslyUsedCost≤a.cost &&
     (!q.1 || !Roll.window q.2.1 a.date || a.qsbsFirstSixAndRedemptions.isSome) then
    some (Norms.costPurchase q.1 a q.2.1)
 else none
theorem cost_and_day (x : Bool × Date × Replacement) (v : Nat) :
 purchase x=some v ↔
  let sold:=x.2.1
  let a:=x.2.2
  let usable:=x.1 ∧ civilDay sold≤civilDay a.date ∧ civilDay a.date≤civilDay sold+59
  a.date.valid ∧ sold.valid ∧ a.previouslyUsedCost≤a.cost ∧
  (usable → a.qsbsFirstSixAndRedemptions.isSome) ∧
  v=if usable ∧ a.qsbsFirstSixAndRedemptions=some true then a.cost-a.previouslyUsedCost else 0 := by
 dsimp only
 simp [purchase,Norms.costPurchase,Roll.window,Roll.available]
 grind

def tacking (q : Nat × Norms.Clock) := Norms.inheritedTime q.1 q.2 == .includePeriod
theorem do_not_borrow_time (q : Nat × Norms.Clock) (v : Bool) :
 some (tacking q)=some v ↔ (v=true ↔ q.1>0 ∧ (q.2=.capitalTerm ∨ q.2=.exclusionTerm)) := by
 have t:=Norms.property_clock q.1 q.2
 cases v <;>simp [tacking] <;>grind

def inOrder (x : GeneralRoll) :=
 let assess:=pricesKnown x && Roll.ordered x.purchases && x.purchases.all (·.previouslyUsedCost==0)
 if assess then (deferred false x).map fun n=>Roll.assign x.date n x.purchases else none
theorem buyer_bases (x : GeneralRoll) (v : List LotBasis) :
 inOrder x=some v ↔ pricesKnown x ∧ Roll.ordered x.purchases ∧
 (∀ z∈x.purchases,z.previouslyUsedCost=0) ∧
 ∃ n,Postponed false x n ∧ v=Roll.assign x.date n x.purchases ∧
    (v.map LotBasis.deferred).sum=n ∧ ∀ z∈v,z.federalBasis+z.deferred=z.stateBasis := by
 have eq : inOrder x=some v ↔ pricesKnown x ∧ Roll.ordered x.purchases ∧
   (∀ z∈x.purchases,z.previouslyUsedCost=0) ∧
   ∃ n,Postponed false x n ∧ Roll.assign x.date n x.purchases=v := by
   simp [inOrder,Option.map_eq_some_iff,bought_after,and_assoc]
 rw [eq]
 constructor
 · rintro ⟨a,b,c,n,t,rfl⟩
   refine ⟨a,b,c,n,t,rfl,?_,Roll.basis_difference x.date x.purchases n⟩
   rw [Roll.assigned_once]
   unfold Postponed at t;split at t <;>omega
 · rintro ⟨a,b,c,n,t,rfl,_⟩
   exact ⟨a,b,c,n,t,rfl⟩
def twoNew (used : Nat) : GeneralRoll :=
 ⟨true,false,true,true,true,true,100000,60000,⟨2025,5,2⟩,
  [⟨⟨2025,5,30⟩,20000,0,some true⟩,⟨⟨2025,6,30⟩,73000,used,some true⟩]⟩
end TaxLaw.StockExclusionLaw

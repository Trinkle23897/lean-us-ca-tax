import TaxLaw.LaterTaxableYear
namespace TaxLaw.ReplacementLaw
open Lean
open Rebuilding (Shares Target Reductions)
def testControl (x : Target) :=
 if x.votesTotal>0 && x.votes≤x.votesTotal && x.nonvotingShares≤x.singleNonvotingClassTotal then
   some (decide (4*x.votesTotal≤5*x.votes ∧ 4*x.singleNonvotingClassTotal≤5*x.nonvotingShares))
 else none
theorem two_measures (x : Target) (v : Bool) :
 testControl x=some v ↔ 0<x.votesTotal ∧ x.votes≤x.votesTotal ∧
   x.nonvotingShares≤x.singleNonvotingClassTotal ∧
   (v=true ↔ Rebuilding.ppm x.votes x.votesTotal≥800000 ∧
     Rebuilding.ppm x.nonvotingShares x.singleNonvotingClassTotal≥800000) := by
 simp [testControl,Rebuilding.includes_exactly_four_fifths];grind

/-- RTC §24947(c) expressly refers to §24943(b), which concerns
    transactions before 1953. Reserve modern California corporate
    substituted basis even if current tax can be calculated. -/
def costShares (ca : Bool) (p : List Nat × Nat × Bool) :=
 if p.2.1≤p.1.sum && (!ca || p.2.2 || p.2.1==0) then
   some (Rebuilding.allocate p.1 (p.1.sum-p.2.1)) else none
theorem basis_after_cash (ca : Bool) (p : List Nat × Nat × Bool) (v : Shares) :
 costShares ca p=some v ↔ (ca → p.2.1>0 → p.2.2) ∧ p.2.1≤p.1.sum ∧
   v.denominator=max 1 p.1.sum ∧ v.numerators=p.1.map (·*(p.1.sum-p.2.1)) ∧
   v.numerators.sum+p.2.1*v.denominator=p.1.sum*v.denominator := by
 by_cases h:p.2.1≤p.1.sum
 · have s:=(Rebuilding.new_bases _ _ h).2
   rcases v with ⟨a,b⟩
   simp [costShares,h,Rebuilding.allocate] at *;grind
 · simp [costShares,h]
def oldBasis (q : Nat × Nat × Int) :=
 let n:=(q.1:Int)-q.2.1+q.2.2
 if n≥0 then some n.toNat else none
theorem gain_minus_loss (q : Nat × Nat × Int) (n : Nat) :
 oldBasis q=some n ↔ (n:Int)+q.2.1=q.1+q.2.2 := by
 simp [oldBasis];omega
structure Inside where
 bought : Target
 decrease : Nat
 basisOfSharesAfter : Nat
 establishedStockBasisDecrease : Bool
 deriving ToJson,FromJson,Repr
def adjustments (x : Inside) :=
 if x.establishedStockBasisDecrease && testControl x.bought==some true then
    some (Rebuilding.reduces x.bought x.decrease x.basisOfSharesAfter) else none
def Ordered (x : Inside) (v : Reductions) :=
 let t:=Rebuilding.held x.bought x.decrease x.basisOfSharesAfter
 let k:=Disposition.steps t
 v.total=min x.decrease (Disposition.stockRemainder t-x.basisOfSharesAfter) ∧
 v.similar.numerators.sum=k.1*v.similar.denominator ∧
 v.depreciable.numerators.sum=k.2.1*v.depreciable.denominator ∧
 v.other.numerators.sum=k.2.2*v.other.denominator ∧
 (k.2.1>0 → k.1=t.similar) ∧ (k.2.2>0 → k.1=t.similar ∧ k.2.1=t.depreciableOthers)
theorem inside_adjustment (x : Inside) (v : Reductions) :
 adjustments x=some v ↔ x.establishedStockBasisDecrease ∧ testControl x.bought=some true ∧
   v=Rebuilding.reduces x.bought x.decrease x.basisOfSharesAfter ∧ Ordered x v := by
 have a:=Rebuilding.target_totals x.bought x.decrease x.basisOfSharesAfter
 have b:=Rebuilding.inside_limit (Rebuilding.held x.bought x.decrease x.basisOfSharesAfter)
 have h:Ordered x (Rebuilding.reduces x.bought x.decrease x.basisOfSharesAfter):=
    ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,b.2.2.2.2.2.2.2⟩
 simp [adjustments];grind
def fourFifths : Inside:=⟨Rebuilding.controlled,80000,200000,true⟩
end TaxLaw.ReplacementLaw

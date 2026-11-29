import TaxLaw.ConversionScope
namespace TaxLaw.Rebuilding
open Lean
open Quoted Conditional Disposition
set_option maxRecDepth 20000
-- The single nonvoting class may be absent. Use actual votes and
-- shares before converting to parts per million for the common API.
def ppm (n d : Nat) := if d == 0 then 1000000 else 1000000*n/d

theorem includes_exactly_four_fifths (n d : Nat) :
    800000 ≤ ppm n d ↔ 4*d ≤ 5*n := by
  by_cases z : d = 0
  · simp [ppm,z]
  · simp [ppm,z,Nat.le_div_iff_mul_le (show d > 0 by omega)]
    omega

theorem controlling_purchase (x : Conversion) (p : Bought) (ca : Bool) (stock : p.stock)
    (h : costEligible ca x p) :
    800000 ≤ p.votePPM ∧ 800000 ≤ p.nonvotingCountPPM ∧
    p.costBasisPurchasedToReplace ∧ (p.date.stamp < x.disposed.stamp → p.heldAtDisposition) ∧
    (¬assistedWeather x.reason → ¬x.disasterHomeOrContents →
      replacementYears ca (boughtUnder x p) = 2 ∧
      p.date.stamp ≤ (conversionWindow ca (boughtUnder x p)).2) := by
  simp [costEligible,stock,control80] at h
  have y : ¬assistedWeather x.reason → ¬x.disasterHomeOrContents →
      replacementYears ca (boughtUnder x p) = 2 := by
    simp [replacementYears,boughtUnder,condemned,stock]; grind
  grind

theorem inside_limit (x : Inside) :
    let r := steps x
    let gap := stockRemainder x-x.stockBasisAfter
    let k := r.1+r.2.1+r.2.2
    let decrease := decide (x.deferredOnStock > 0)
    interpret (.implication insideStock) (some true) (given decrease) = implied decrease ∧
    k = min x.deferredOnStock gap ∧
    (gap ≥ x.deferredOnStock → k = x.deferredOnStock) ∧
    (x.stockBasisAfter ≥ stockRemainder x → k = 0) ∧
    r.1 ≤ x.similar ∧ r.2.1 ≤ x.depreciableOthers ∧ r.2.2 ≤ x.other ∧
    (r.2.1 > 0 → r.1 = x.similar) ∧
    (r.2.2 > 0 → r.1 = x.similar ∧ r.2.1 = x.depreciableOthers) := by
  refine ⟨consequences insideStock (by decide) _,?_⟩
  dsimp [steps,stockRemainder]; omega

theorem split_class (bases : List Nat) (reduction : Nat) (h : reduction ≤ bases.sum) :
    let s := allocate bases reduction
    let multiple := decide (bases.length > 1)
    interpret (.implication insideAllocation) (some true) (given multiple) = implied multiple ∧
    s.numerators.sum = reduction*s.denominator ∧
    (∀ b ∈ bases, b*reduction ∈ s.numerators ∧
      b*reduction ≤ b*s.denominator ∧
      b*reduction + b*(s.denominator-reduction) = b*s.denominator) := by
  refine ⟨consequences insideAllocation (by decide) _,(share_total _ _ h).1,?_⟩
  have k : reduction ≤ (allocate bases reduction).denominator := by simp [allocate]; omega
  intro b m
  exact ⟨List.mem_map.mpr ⟨b,m,rfl⟩,Nat.mul_le_mul_left b k, by
    rw [←Nat.mul_add,Nat.add_sub_of_le k]⟩

structure Target where
  similarAtControl : List Nat
  otherDepreciable1017 : List Nat
  remainder : List Nat
  votes : Nat
  votesTotal : Nat
  nonvotingShares : Nat
  singleNonvotingClassTotal : Nat
  deriving Repr, FromJson, ToJson

def held (t : Target) (defer final : Nat) : Inside :=
  ⟨defer,final,t.similarAtControl.sum,t.otherDepreciable1017.sum,t.remainder.sum⟩

structure Reductions where
  total : Nat
  similar : Shares
  depreciable : Shares
  other : Shares
  deriving DecidableEq, ToJson, Repr

def reduces (t : Target) (defer final : Nat) : Reductions :=
  let r := steps (held t defer final)
  ⟨r.1+r.2.1+r.2.2,allocate t.similarAtControl r.1,
     allocate t.otherDepreciable1017 r.2.1,allocate t.remainder r.2.2⟩

theorem target_totals (t : Target) (d f : Nat) :
    let z := reduces t d f
    let r := steps (held t d f)
    z.total = min d (t.similarAtControl.sum+t.otherDepreciable1017.sum+t.remainder.sum-f) ∧
    z.similar.numerators.sum = r.1*z.similar.denominator ∧
    z.depreciable.numerators.sum = r.2.1*z.depreciable.denominator ∧
    z.other.numerators.sum = r.2.2*z.other.denominator := by
  obtain ⟨_,a,_,_,b,c,e,_⟩ := inside_limit (held t d f)
  exact ⟨a,(share_total _ _ b).1,(share_total _ _ c).1,(share_total _ _ e).1⟩
end TaxLaw.Rebuilding

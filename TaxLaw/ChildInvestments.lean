import TaxLaw.ChildElections
namespace TaxLaw.ChildRates
open Lean
open TaxCode.Individual

/-- Common 2025 federal and state amounts. No tax-exempt income,
    disability trust, PFD, foreign income, preference or special gain. -/
structure Items where
  interestOtherOrdinaryDividends : Nat
  qualifiedDividends : Nat
  capitalGainDistributions : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

def Items.total (p : Items) := p.interestOtherOrdinaryDividends + p.qualifiedDividends + p.capitalGainDistributions

-- The IRS permits at least three decimal places. Use six for
-- ratios and the whole-dollar option on each worksheet line.
def part (amount bucket gross : Nat) :=
  let millionths := (1000000*bucket + gross/2)/gross
  (amount*millionths+500000)/1000000

-- 8814 lines 9, 10 and 12. Report an incompatible rounding
-- choice instead of synthesizing a negative ordinary component.
def shift (p : Items) : Items :=
  let after := p.total - 2700
  let q := part after p.qualifiedDividends p.total
  let d := part after p.capitalGainDistributions p.total
  ⟨after-q-d,q,d⟩

-- 8615 line 5 worksheet 1. In this family the child deducts
-- $1,350 and has no earned income. Lines 3 and 5 thus agree.
def pool (p : Items) : Items :=
  let after := p.total-2700
  let q := min after (p.qualifiedDividends - part 2700 p.qualifiedDividends p.total)
  let d := min (after-q) (p.capitalGainDistributions - part 2700 p.capitalGainDistributions p.total)
  ⟨after-q-d,q,d⟩

theorem capital_classes (p : Items) :
    (pool p).total = p.total-2700 ∧
    (pool p).qualifiedDividends ≤ p.qualifiedDividends ∧
    (pool p).capitalGainDistributions ≤ p.capitalGainDistributions ∧
    ((shift p).total = p.total-2700 ↔
     (shift p).qualifiedDividends + (shift p).capitalGainDistributions ≤ p.total-2700) := by
  simp only [pool, shift, Items.total]
  omega

def taxForm (f : Filing) (taxable qd gain : Nat) :=
  (Capital.regular (Taxable.columns f ⟨taxable,qd,gain,0,0,0⟩)).toNat

def minorFor (p : Items) (age : Nat) (student : Bool) : Taxable.Minor :=
  (interest ⟨age,student,p.total,true,false,false,true⟩).child

def share8615 (p : Items) (age : Nat) (student : Bool) (parentTaxable : Nat) : Taxable.FamilyTax :=
  let n := pool p
  let agi := p.total
  let taxable := agi-1350
  let child := minorFor p age student
  ⟨child, [], taxForm .single taxable p.qualifiedDividends p.capitalGainDistributions,
     taxForm .single (taxable-n.total)
       (p.qualifiedDividends-n.qualifiedDividends) (p.capitalGainDistributions-n.capitalGainDistributions),
     taxForm .mfj parentTaxable 0 0,
     taxForm .mfj (parentTaxable+n.total) n.qualifiedDividends n.capitalGainDistributions⟩

theorem line5 (p : Items) (age : Nat) (st : Bool) (ok : covered (minorFor p age st)) (ti : Nat) :
    Taxable.netUnearned (share8615 p age st ti).child = (pool p).total := by
  rw [(capital_classes p).1]
  change Taxable.netUnearned (minorFor p age st) = _
  simp only [Taxable.netUnearned,(coverage _).mpr ok,ite_true]
  simp [minorFor,interest]
  omega

-- No sibling. Share of the incremental tax is exactly one.
theorem whole_increase (p : Taxable.FamilyTax) (alone : p.qualifyingSiblings = []) :
    let increase := p.parentIncludingEntirePool - p.parentAlone
    let withParent := p.taxOnChildReducedByNet + increase
    Rules.Clauses (Taxable.netUnearned p.child > 0) (withParent < p.childTax)
      p.childTax withParent p.childTax (Taxable.allocation p) := by
  dsimp only
  by_cases h : Taxable.netUnearned p.child = 0
  · simp [Taxable.allocation,Rules.Clauses,h]
  · let n := Taxable.netUnearned p.child
    have pos : n > 0 := by dsimp [n]; omega
    have hhalf : n/2 < n := by omega
    have exactRatio (x : Nat) : (x*n+n/2)/n = x := by
      rw [Nat.mul_comm x n,Nat.mul_add_div pos, Nat.div_eq_of_lt hhalf]
      rfl
    have eqn : Taxable.pooled p = n := by simp [Taxable.pooled,alone,n]
    simp only [Taxable.allocation,h,ite_false,eqn,Rules.Clauses]
    rw [exactRatio]
    omega
end TaxLaw.ChildRates

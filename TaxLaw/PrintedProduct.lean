import TaxLaw.PrintedRate
namespace TaxLaw.Quoted
open Lean
open California.Statute

-- Units are the caller's units. For example, if a base is in cents
-- then top/bottom is a fraction of a cent. No filing round-off here.
structure Basis where
  operative : Option Coefficient
  base : Option Nat
  comparisonValue : Option Nat
  deriving FromJson,ToJson,Repr

structure Product where
  exactValue : Coefficient
  predicate : Option Bool
  deriving ToJson,Repr,DecidableEq

def sameRate (a b : Coefficient) :=
  b.bottom > 0 && a.bottom > 0 && a.top*b.bottom == b.top*a.bottom

def testPortion (p : Percent) (x : Basis) : Option Product := do
  let confirmed ← x.operative
  let base ← x.base
  let printed := ratio p.amount
  if !sameRate printed confirmed then none else
    let c : Coefficient := ⟨printed.top*base, printed.bottom⟩
    if p.cue == "" then
      if x.comparisonValue.isSome then none else some ⟨c,none⟩
    else
      let op ← comparison? p.cue
      let v ← x.comparisonValue
      some ⟨c,some (op.test (v*c.bottom) c.top)⟩

def Proportional (p : Percent) (x : Basis) (r : Product) : Prop :=
  let c := ratio p.amount
  ∃ a b, x.operative = some a ∧ x.base = some b ∧
    c.bottom > 0 ∧ a.bottom > 0 ∧ c.top*a.bottom = a.top*c.bottom ∧
    r.exactValue = ⟨c.top*b,c.bottom⟩ ∧
    ((p.cue = "" ∧ x.comparisonValue = none ∧ r.predicate = none) ∨
     (p.cue ≠ "" ∧ ∃ op v ok, comparison? p.cue = some op ∧ x.comparisonValue = some v ∧
        r.predicate = some ok ∧
        (ok = true ↔ relationCents op (v*c.bottom) (c.top*b : Nat))))

private theorem compared (op : Comparison) (l v : Int) (b : Bool) :
    (b = true ↔ relationCents op l v) ↔ b = op.test l v := by
  cases op <;> cases b <;> simp [relationCents,Comparison.test]

theorem product_check (p : Percent) (x : Basis) (r : Product) :
    testPortion p x = some r ↔ Proportional p x r := by
  simp only [testPortion,Proportional,sameRate,compared]
  cases x.operative <;> cases x.base <;> simp
  split <;> simp_all
  · cases r; cases x.comparisonValue <;> simp_all <;> grind
  · cases comparison? p.cue <;> cases x.comparisonValue <;> simp_all
    cases r; simp; grind

theorem same_total (p : Percent) (x : Basis) (r : Product) (ok : testPortion p x = some r) :
    ∃ a b, x.operative = some a ∧ x.base = some b ∧
      a.bottom > 0 ∧ r.exactValue.bottom > 0 ∧
      r.exactValue.top*a.bottom = a.top*b*r.exactValue.bottom := by
  obtain ⟨a,b,i,j,m,n,eq,value,_⟩ := (product_check ..).mp ok
  refine ⟨a,b,i,j,n,?_,?_⟩
  · simpa [value]
  · simp only [value]
    simpa only [Nat.mul_right_comm] using congrArg (fun z => z*b) eq
end TaxLaw.Quoted

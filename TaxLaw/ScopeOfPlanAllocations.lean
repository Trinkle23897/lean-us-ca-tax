import TaxLaw.EndOfProhibitedPeriod
namespace TaxLaw.RetirementLaw
open Lean
/-- The tax in §4979A reaches both dispositions. The 1042 and
    664(g) restrictions themselves take different sets of facts. -/
def takesAward (bequest : Option Bool) : AllocationToWorker → Bool
  | .sold _ => bequest != some true
  | .bequest .. => bequest != some false

def costInScope (bequest : Option Bool) (x : AllocationToWorker) :=
  if takesAward bequest x then some (allocationCosts x) else none

theorem allocation_scope (b : Option Bool) (x : AllocationToWorker) (v : Bool × Nat × Nat) :
    costInScope b x=some v ↔ takesAward b x ∧ (v.1 ↔ DisallowedOwnership x) ∧
      (v.1 → v.2.1=accountValue x) ∧ (¬v.1 → v.2.1=0) ∧ v.2.2=50*v.2.1 := by
  by_cases ok : takesAward b x
  · simpa [costInScope,ok] using prohibited_and_deemed x v
  · simp [costInScope,ok]

def saleNotice : StockViolation → Bool
  | .prohibited1042 _ => true
  | _ => false

def scopedExpiry (salesOnly : Bool) (e : StockViolation × Option California.Date) :=
  if salesOnly && !saleNotice e.1 then none else earliestExpiry e

theorem assessment_scope (salesOnly : Bool) (e : StockViolation × Option California.Date)
    (v : AssessmentProtection) :
    scopedExpiry salesOnly e=some v ↔
      (salesOnly → saleNotice e.1) ∧ MinimumPeriod e v := by
  unfold scopedExpiry
  split <;> simp_all [later_of_allocation_and_notice]
end TaxLaw.RetirementLaw

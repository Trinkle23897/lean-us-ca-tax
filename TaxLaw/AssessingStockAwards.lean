import TaxLaw.SPlanConcentration
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- The first allocation of the pertinent securities controls the
    1042/664(g) floor. For §409(p) use the triggering allocation or
    ownership date. Distinguish a missing notice from an invalid date. -/
inductive StockViolation where
  | prohibited1042 (firstAllocation : Date)
  | bequest664 (firstAllocation : Date)
  | reason409p (allocationOrOwnership : Date)
  deriving Repr, ToJson, FromJson

def prescribedDay : StockViolation → Date
  | .prohibited1042 d | .bequest664 d | .reason409p d => d

inductive AssessmentProtection where
  | pendingNotice
  | cannotExpireBefore (day : Date)
  deriving DecidableEq, Repr, ToJson

def earliestExpiry (e : StockViolation × Option Date) : Option AssessmentProtection :=
  let d := prescribedDay e.1
  if !d.valid then none else
  match e.2 with
  | none => some .pendingNotice
  | some n =>
     let deadline := ISO.afterMonths (if n.stamp>d.stamp then n else d) 36
     if n.valid && deadline.valid then some (.cannotExpireBefore deadline) else none

def MinimumPeriod (e : StockViolation × Option Date) : AssessmentProtection → Prop
  | .pendingNotice => (prescribedDay e.1).valid ∧ e.2=none
  | .cannotExpireBefore expiry =>
    (prescribedDay e.1).valid ∧ expiry.valid ∧ ∃ n ∈ e.2, n.valid ∧
        (n.stamp>(prescribedDay e.1).stamp → expiry=ISO.afterMonths n 36) ∧
        (n.stamp≤(prescribedDay e.1).stamp → expiry=ISO.afterMonths (prescribedDay e.1) 36)

theorem later_of_allocation_and_notice (e : StockViolation × Option Date) (v : AssessmentProtection) :
    earliestExpiry e=some v ↔ MinimumPeriod e v := by
  cases h:e.2 <;> cases v <;> simp [earliestExpiry,MinimumPeriod,h] <;> grind
end TaxLaw.RetirementLaw

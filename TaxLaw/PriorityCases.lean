import TaxLaw.PriorityTransfer
namespace TaxLaw.PriorityCases
open Lean

inductive Task where
  | qbiOpening (facts : Priority.Schedule)
  | parentS (facts : Priority.Parent)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | qbiOpening (r : Priority.Deducted)
  | parentS (r : Priority.Bill)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .qbiOpening q => toJson q
    | .parentS q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .qbiOpening x => return .qbiOpening (← Priority.deduction x)
  | .parentS x => return .parentS (← Priority.parent x)
-- This is the only 2026 deduction worksheet in this group. The
-- issuer year must agree with the case, even inside a valid envelope.
def yearOf : Task → Nat
  | .qbiOpening q => q.year.year
  | .parentS _ => 2025

def dated (year : Nat) (unresolved : List String) (what : Task) : Except String Answer :=
  if year = yearOf what ∧ unresolved = [] then run what
  else .error "Wrong tax year for this schedule or unresolved legal facts"

theorem consistent (y : Nat) (u : List String) (q : Task) (r : Answer) :
    dated y u q = .ok r ↔ y = yearOf q ∧ u = [] ∧ run q = .ok r := by
  unfold dated; split <;> grind
end TaxLaw.PriorityCases

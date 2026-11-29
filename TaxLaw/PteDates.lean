import TaxLaw.OwnerChecks
import TaxLaw.ReturnDates
namespace TaxLaw.PteLedger
open Lean
open Quoted
open California (Date)

/-! Complete calendar 2025 for one CA S corporation. Separate legal
    effective payment date from the date of the deductible cash outlay.
    Assume no other postponements, date corrections or adjustments. -/
def initial (la : Bool) : Date :=
  if la then ⟨2025,10,15⟩ else ⟨2025,6,16⟩
def payBalance : Date := ⟨2026,3,16⟩
def fileBy (extension : Bool) : Date := if extension then ⟨2026,9,15⟩ else payBalance

set_option maxRecDepth 5000 in
theorem calendar :
    Returns.following ⟨2025,6,15⟩ [] = some (initial false) ∧
    Returns.following (Returns.fifteenth ⟨2025,12,31⟩ 3) [] = some payBalance ∧
    Returns.following (Returns.fifteenth ⟨2025,12,31⟩ 9) [] = some (fileBy true) :=
  by decide +kernel

inductive Book where | elective | other
  deriving FromJson, ToJson, Repr, DecidableEq
structure Payment where
  receipt : String
  book : Book
  taxYear : Nat
  effective : Date
  cashPaid : Date
  dollars : Nat
  deriving ToJson, FromJson, Repr

def thisElection (p : Payment) := p.taxYear == 2025 && p.book == .elective
def sumIf (f : Payment → Bool) (xs : List Payment) : Nat :=
  (xs.map fun p => if thisElection p && f p then p.dollars else 0).sum
def byDate (due : Date) := sumIf (fun p => p.effective.stamp ≤ due.stamp)
def thisCashYear := sumIf (fun p => p.cashPaid.year == 2025)

theorem separate_payments (p : Payment) (ps : List Payment) (f : Payment → Bool)
    (other : p.taxYear ≠ 2025 ∨ p.book ≠ .elective) :
    sumIf f (p::ps) = sumIf f ps := by
  rcases other with h|h <;> simp [sumIf,thisElection,h]

theorem inclusive (p : Payment) (ps : List Payment) (d : Date) (ok : thisElection p) :
    byDate d (p::ps) = (if p.effective.stamp ≤ d.stamp then p.dollars else 0) + byDate d ps := by
  simp [byDate,sumIf,ok]

theorem postponed (ps : List Payment) : byDate (initial false) ps ≤ byDate (initial true) ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    by_cases ok : thisElection p
    · rw [inclusive _ _ _ ok,inclusive _ _ _ ok]
      have : (initial false).stamp ≤ (initial true).stamp := by decide
      split <;> split <;> omega
    · simpa [byDate,sumIf,ok] using ih
end TaxLaw.PteLedger

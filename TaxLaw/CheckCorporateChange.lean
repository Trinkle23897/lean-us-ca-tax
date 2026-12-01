import TaxLaw.CheckCorporatePredecessor

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

def versionAt (old current : String) (change : Nat) (day : Date) :=
  if day.stamp < change then old else current

def SelectedText (old current : String) (change : Nat) (day : Date) (key : String) :=
  (day.stamp ≥ change ∧ key = current) ∨ (day.stamp < change ∧ key = old)

theorem takes_effect (former current : String) (change : Nat) (day : Date) (k : String) :
    versionAt former current change day = k ↔ SelectedText former current change day k := by
  unfold versionAt SelectedText
  grind

end TaxLaw.CheckCorporate

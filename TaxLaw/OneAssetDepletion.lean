import TaxLaw.ElectionForMineralCosts
import TaxLaw.Depletion
namespace TaxLaw.MinimumLaw
open Lean
open Extraction (Deposit Depleted verified allowance)

inductive DepletionRule where
  | percentage | oilAndGas | personalCA
  deriving Repr, DecidableEq

def coversAsset (k : DepletionRule) (x : Deposit) : Bool :=
  verified x && match k with
    | .percentage => !Extraction.well x.mineral
    | .oilAndGas => Extraction.well x.mineral
    | .personalCA => !x.corporate291

def deductAsset (k : DepletionRule) (x : Deposit) : Option Depleted :=
  if coversAsset k x then some (allowance (k == .personalCA) x) else none

theorem cost_is_floor (k : DepletionRule) (x : Deposit) (v : Depleted) :
    deductAsset k x = some v ↔ coversAsset k x ∧ v = allowance (k == .personalCA) x ∧
    v.costDepletion ≤ v.allowance ∧ v.allowance + v.basisLeft = max v.allowance x.adjustedMineralBasis ∧
    (k = .personalCA → Extraction.removed x.mineral → v.allowance = Extraction.cost x) := by
  have h (ca : Bool) :
      let z := allowance ca x
      z.costDepletion ≤ z.allowance ∧ z.allowance + z.basisLeft = max z.allowance x.adjustedMineralBasis := by
    cases q : x.fuel? <;> simp only [allowance, q]
    · omega
    · split <;> omega
  have localRule := Extraction.cost_preserved x
  simp only [deductAsset]
  grind

def marginalRate (previousReferencePriceCents : Nat) :=
  min 25 (15 + (2000 - previousReferencePriceCents)/100)

theorem whole_dollar_limit (price v : Nat) :
    some (marginalRate price) = some v ↔
      (price ≤ 1000 ∧ v=25) ∨ (price > 1900 ∧ v=15) ∨
      (15 < v ∧ v < 25 ∧ 3400 < price+100*v ∧ price+100*v ≤ 3500) := by
  simp [marginalRate]
  omega

theorem notice_2025_20 : marginalRate 7448 = 15 := by decide +kernel

def mineOwner (coal : Bool) : Deposit :=
  {(Extraction.mineralCase (!coal)).deposit with corporate291 := false}
def wellOwner (retail : Nat) : Deposit :=
  {(Extraction.petroleumCase retail).deposit with corporate291 := false}
end TaxLaw.MinimumLaw

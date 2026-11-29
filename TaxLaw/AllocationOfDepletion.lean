import TaxLaw.OneAssetDepletion
namespace TaxLaw.MinimumLaw
open Lean
structure Units where
  adjusted1011ForGain : Nat
  adjustedByDifferentSubchapterIRule : Option Nat
  previousEstimate : Nat
  establishedNewRecoverableUnitsForSubsequentYear : Option Nat
  takenThisYear : Nat
  deriving Repr,ToJson,FromJson

def basis611 (p : Units) := p.adjustedByDifferentSubchapterIRule.getD p.adjusted1011ForGain
def revisedQuantity (p : Units) :=
  p.establishedNewRecoverableUnitsForSubsequentYear.getD p.previousEstimate

/-- A new estimate changes the quantity divisor. Use adjusted
    basis for gain even if the property has a different loss basis. -/
def reviseDepletion (q : Units) : Option (Nat × Nat × Nat) :=
  let n := revisedQuantity q
  let b := basis611 q
  if n=0 ∨ q.takenThisYear > n then none
  else some (b,n,min b (DRD.ratio q.takenThisYear n b))

theorem only_revise_units (q : Units) (v : Nat × Nat × Nat) :
    reviseDepletion q = some v ↔
      v.1 = basis611 q ∧ v.2.1 = revisedQuantity q ∧ 0 < v.2.1 ∧ q.takenThisYear ≤ v.2.1 ∧
      v.2.2 = min v.1 (DRD.ratio q.takenThisYear v.2.1 v.1) := by
  obtain ⟨b,n,d⟩ := v
  simp only [reviseDepletion]
  grind

theorem apply_to_deposit (q : Units) (x : Extraction.Deposit)
    (u : revisedQuantity q = x.recoverableIncludingTaken)
    (b : basis611 q = x.adjustedMineralBasis)
    (t : q.takenThisYear = x.costUnitsTaken) (ok : Extraction.verified x) :
    reviseDepletion q = some (basis611 q,revisedQuantity q,Extraction.cost x) := by
  apply (only_revise_units ..).mpr
  simp only [Extraction.verified,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [u,b,t,Extraction.cost,true_and,and_true]
  omega

inductive Parties where
  | lease | lifeRemainder | trust | estate
  deriving DecidableEq,Repr,ToJson,FromJson
inductive Weights where
  | equitable | lifeOnly | underInstrument | allocableIncome
  deriving DecidableEq,Repr,ToJson

def allocateTo (z : Parties × Bool) : Weights :=
  match z.1 with
  | .lease => .equitable
  | .lifeRemainder => .lifeOnly
  | .trust => if z.2 then .underInstrument else .allocableIncome
  | .estate => .allocableIncome

theorem beneficiaries_and_life_tenant (z : Parties × Bool) (v : Weights) :
    some (allocateTo z) = some v ↔
     (z.1 = .lease ∧ v = .equitable) ∨ (z.1 = .lifeRemainder ∧ v = .lifeOnly) ∨
     (z.1 = .trust ∧ z.2 ∧ v = .underInstrument) ∨
     ((z.1 = .estate ∨ (z.1 = .trust ∧ ¬z.2)) ∧ v = .allocableIncome) := by
  obtain ⟨k,b⟩ := z
  cases k <;> cases b <;> simp [allocateTo] <;> exact eq_comm
end TaxLaw.MinimumLaw

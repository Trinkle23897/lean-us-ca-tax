import TaxLaw.PercentageProperty
namespace TaxLaw.Portion
open Lean
open Quoted
open StateLiability California

theorem retail (u : Bool) (t : Transaction) (period : 19740401 ≤ t.day.stamp) :
    let value := basis u t
    let payable := taxableEvent u t && !excludedSale u t
    interpret (.percentage ⟨.caml 4 3 4,""⟩) (some payable) (observed 47500 1000000 value)
       = (if payable then component 19 400 value else .outside) ∧
    baseLevy u t = if payable then (19*value)*2500 else 0 := by
  have h := later_rate u _ period
  simp only [baseLevy,h]
  cases taxableEvent u t && !excludedSale u t <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact ⟨rfl,True.intro⟩
  · refine ⟨scalar (by decide) rfl (by decide) rfl,?_⟩
    omega

theorem one_component (n partialBase district : Nat) (u : Bool) (d : Date) (y : d.year = 2025) :
    interpret (.percentage ⟨.caml 4 3 4,""⟩) (some true) (observed 47500 1000000 n) =
      component 19 400 n ∧
    Sales.gross n partialBase (Sales.statewide+district) =
      (n*(19*2500 + 2500 + 5000 + 5000 + 12500 + district) - partialBase*39375 + 500000) / 1000000 := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,?_⟩
  rw [StateLiability.applied_rate n partialBase district u d y]
  have post : 19740401 ≤ d.stamp := by unfold Date.stamp; omega
  rw [later_rate u _ post]
end TaxLaw.Portion

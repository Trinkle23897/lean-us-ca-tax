import TaxLaw.CreditsOutsideAGroup
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (GroupCredits belongs Capped capped aggregateTax allowance otherwiseUsable available)
structure Aggregate where
  unit : GroupCredits
  budget : Budget
  deriving Repr,ToJson,FromJson
def testOf (f : Aggregate) : CapTest := ⟨f.unit.year,f.unit.incomeThen,f.budget⟩
/-- Each member reports only the otherwise usable credits left at the
    right turn. An assignment or pass-through is counted at its recipient. -/
def checkGroup (k : CapVersion) (f : Aggregate) : Option Capped :=
 if inForce k (testOf f) = some true ∧ belongs f.unit then some (capped f.unit) else none
def AccountsFor (g : GroupCredits) (v : Capped) :=
   v.category = Conform.era g.year ∧
   v.available = available g ∧ v.otherwiseUsable = otherwiseUsable g ∧
   v.aggregateCeiling = allowance g ∧
   v.current = min v.otherwiseUsable v.aggregateCeiling ∧
   v.current + v.solelyBecauseOfCap = v.otherwiseUsable ∧
   v.current + v.solelyBecauseOfCap + v.unavailableForOtherReasons = v.available ∧
   (v.extendUnusedCarry = true ↔ 0 < v.solelyBecauseOfCap ∧
      v.category ∈ [.oldHalf,.early,.fiveMillion])
theorem each_carry (g : GroupCredits) (b : belongs g) :
   AccountsFor g (capped g) := by
  have a := Conform.available_limit g b
  simp [AccountsFor,capped]; omega
theorem distinct_denials (k : CapVersion) (f : Aggregate) (v : Capped) :
   checkGroup k f = some v ↔ inForce k (testOf f)=some true ∧ belongs f.unit ∧ AccountsFor f.unit v := by
  constructor
  · simp only [checkGroup]
    intro t
    split at t
    next h => cases t; exact ⟨h.1,h.2,each_carry _ h.2⟩
    next => simp at t
  · rintro ⟨f1,f2,h⟩
    simp only [checkGroup,ite_eq_left (And.intro f1 f2),Option.some.injEq]
    have good := each_carry _ f2
    unfold AccountsFor at h good
    generalize capped f.unit = u at good ⊢
    cases u; cases v; grind

theorem after_2029 (g : GroupCredits) (h : g.year ≥ 2030) :
   allowance g = max 5000000 (7 * aggregateTax g / 10) ∧
   (capped g).extendUnusedCarry = false := by
  have hi : Conform.era g.year = .percentage := by unfold Conform.era;grind
  simp [allowance,capped,hi,Nat.mul_comm]

/-- Calendar years in which any portion of this specific credit was
    unavailable because of a period-extending cap, once per year. -/
def periodsAdded (yearEffects : List (Nat × Capped)) :=
  ((yearEffects.filter (fun pair => pair.2.extendUnusedCarry)).map Prod.fst).eraseDups
theorem extend_only_if_denied (ys : List (Nat × Capped)) (y : Nat) :
  y ∈ periodsAdded ys ↔ ∃ v, (y,v) ∈ ys ∧ v.extendUnusedCarry := by
  simp [periodsAdded]
end TaxLaw.ConstructionLaw

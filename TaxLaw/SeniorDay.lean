import TaxLaw.ExemptionBase
namespace TaxLaw.OrdinaryBase
open Lean
open Kin TaxCode.Individual
theorem birthday_boundary (p : Person) (calendar : p.age = 64) :
    (deductionAge ⟨1961,1,1⟩ p).age = 65 ∧ (deductionAge ⟨1961,1,2⟩ p).age = 64 ∧
    filerAge32 ⟨1961,1,1⟩ ∧ filerAge32 ⟨1961,1,2⟩ ∧ !filerAge32 ⟨1960,12,31⟩ := by
  exact ⟨rfl,calendar,rfl,rfl,rfl⟩

theorem deadline_ssn (employment timely recorded : Bool) :
    effectiveSSN24 employment timely recorded ↔ employment ∧ timely ∧ recorded := by
  simp [effectiveSSN24]; grind

abbrev Seniors := Personal.Input
abbrev SeniorTax := Personal.Output
def ageChecked (q : Seniors) : Except String SeniorTax :=
  if q.kin.isNone then .error "The birthday comparison requires dates of birth and actual calendar age."
  else Personal.calculate q
def januaryReturn (day income : Nat) (joint : Bool) : Seniors :=
  let date : California.Date := ⟨1961,1,day⟩
  let adult : Person := {age:=64}
  let h := {California.Examples.worker with
    head := adult, wages := income,
    filing := if joint then .mfj else .single, spouse := if joint then some adult else none}
  let k : HouseholdFacts := {
    headBorn := date, jointSpouseBorn := if joint then some date else none,
    candidates := [],verifiedDomesticFacts := true,marital := if joint then .married else .unmarried,
    home := ⟨12000,12000⟩}
  {Cases.baseline with base := {Cases.baseline.base with household := h},kin := some k}
end TaxLaw.OrdinaryBase

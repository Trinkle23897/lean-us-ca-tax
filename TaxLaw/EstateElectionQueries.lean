import TaxLaw.ConservationAtDeath

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DeathValuationChoice where
  | land2031 (facts : LandElection)
  | period2032 (facts : ValuationChoice)
  deriving Repr, ToJson, FromJson

def deathElectionValues : DeathValuationChoice → Plan Effect
  | .land2031 x => ⟨"US:2031",conservationRows x⟩
  | .period2032 x => ⟨"US:2032",electSixRows x⟩

def propertyElectionRule := readPlan deathElectionValues
theorem propertyElection_cases (k : String) (x : DeathValuationChoice) (v : Judgments Effect) :
    resolve (propertyElectionRule k) x = some v ↔ permits (propertyElectionRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

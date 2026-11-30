import TaxLaw.ContractReservesOnReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ContractsAndReserves where
  | reserves807 (x : ReserveSheet)
  | variable817 (x : VariableInsurer)
  | guarantee817a (x : GuaranteedContract)
  | assets818 (x : SpecialLifeItems)
  deriving Repr, FromJson, ToJson

def insuranceReservesPlan : ContractsAndReserves → Plan Effect
  | .reserves807 x => ⟨"US:807",movementRows x⟩
  | .variable817 x => ⟨"US:817",variableRows x⟩
  | .guarantee817a x => ⟨"US:817A",guaranteedRows x⟩
  | .assets818 x => ⟨"US:818",lifeSpecialRows x⟩

abbrev insuranceReservesRule := readPlan insuranceReservesPlan
theorem insuranceReserves_cases (k : String) (q : ContractsAndReserves) (v : Judgments Effect) :
    resolve (insuranceReservesRule k) q = some v ↔ permits (insuranceReservesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

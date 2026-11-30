import TaxLaw.LimitsOnVehicleUse

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CostsThroughPlacementFacts where
  | secUS_263 (facts : CapitalPlan)
  | secUS_263A (facts : Capital263A)
  | secUS_277 (facts : Overhead.Organization)
  | secUS_280B (facts : Overhead.Site)
  | secUS_280H (facts : CorporatePayments280)
  | secUS_280F (facts : Vehicle280)
  deriving Repr, ToJson, FromJson

def currentCostsPlan : CostsThroughPlacementFacts → Plan Effect
  | .secUS_263 x => ⟨"US:263",cost263 x⟩
  | .secUS_263A x => ⟨"US:263A",Capital263A.lines x⟩
  | .secUS_277 x => ⟨"US:277",member277 x⟩
  | .secUS_280B x => ⟨"US:280B",site280 x⟩
  | .secUS_280H x => ⟨"US:280H",payments280 x⟩
  | .secUS_280F x => ⟨"US:280F",Vehicle280.lines x⟩

def currentCostsRule := readPlan currentCostsPlan
theorem currentCosts_cases (k : String) (x : CostsThroughPlacementFacts) (v : Judgments Effect) :
    resolve (currentCostsRule k) x = some v ↔ permits (currentCostsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

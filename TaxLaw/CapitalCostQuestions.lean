import TaxLaw.YearBuildings

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CapitalElection where
  | sulfur179B (facts : SulfurCost)
  | refinery179C (facts : RefineryAsset)
  | building179D (facts : EnergyProject)
  | safety179E (facts : SafetyExpense)
  | production181 (facts : MediaProduction)
  | california17201_4 (facts : Bool)
  | california17257 (facts : Bool)
  | california17257_2 (facts : Bool)
  | california17257_4 (facts : Bool)
  | california17201_5 (facts : Bool)
  deriving Repr, ToJson, FromJson

def capitalExpensePlan : CapitalElection → Plan Effect
  | .sulfur179B x => ⟨"US:179B",sulfurRows x⟩
  | .refinery179C x => ⟨"US:179C",refineryRows x⟩
  | .building179D x => ⟨"US:179D",energyRows x⟩
  | .safety179E x => ⟨"US:179E",safetyRows x⟩
  | .production181 x => ⟨"US:181",mediaRows x⟩
  | .california17201_4 x => ⟨"17201.4",excludesFederalExpense "179B" x⟩
  | .california17257 x => ⟨"17257",excludesFederalExpense "179C" x⟩
  | .california17257_2 x => ⟨"17257.2",excludesFederalExpense "179D" x⟩
  | .california17257_4 x => ⟨"17257.4",excludesFederalExpense "179E" x⟩
  | .california17201_5 x => ⟨"17201.5",excludesFederalExpense "181" x⟩

def capitalElectionsRule := readPlan capitalExpensePlan
theorem capitalElections_cases (k : String) (x : CapitalElection) (v : Judgments Effect) :
    resolve (capitalElectionsRule k) x = some v ↔ permits (capitalElectionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

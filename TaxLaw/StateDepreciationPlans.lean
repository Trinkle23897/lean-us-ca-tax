import TaxLaw.SingleAssetRecoveryCA
import TaxLaw.CompanyFirstYearCA

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateExpenseAsset where
  | tax24349 (x : RecoveringAsset)
  | tax24349z1 (x : (Machine.Car × Bool))
  | tax24350 (x : Machine.Work)
  | tax24352z5 (x : Machine.Salvage)
  | tax24353 (x : (Nat × Bool))
  | tax24354z1 (x : DepreciatedBuilding)
  | tax24356 (x : ExpensingCA)
  | tax24356z1 (x : (Machine.Object × Nat))
  deriving Repr, FromJson, ToJson

def stateDepreciationPlan : StateExpenseAsset → Plan Effect
  | .tax24349 x => ⟨"24349",wearRows x⟩
  | .tax24349z1 x => ⟨"24349.1",officialCarCA x⟩
  | .tax24350 x => ⟨"24350",acceleratedCA x⟩
  | .tax24352z5 x => ⟨"24352.5",salvageCA x⟩
  | .tax24353 x => ⟨"24353",leaseBasisCA x⟩
  | .tax24354z1 x => ⟨"24354.1",buildingRows x⟩
  | .tax24356 x => ⟨"24356",expensingRows x⟩
  | .tax24356z1 x => ⟨"24356.1",nonconform179Rows x⟩

abbrev stateDepreciationRule := readPlan stateDepreciationPlan
theorem stateDepreciation_cases (k : String) (q : StateExpenseAsset) (v : Judgments Effect) :
    resolve (stateDepreciationRule k) q = some v ↔ permits (stateDepreciationRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

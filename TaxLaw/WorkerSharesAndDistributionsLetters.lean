import TaxLaw.PaymentsOfEmployeeStock

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive WorkerSharesAndDistributionsQuery where
  | code409 (x : EmployerStockElection)
  deriving Repr, FromJson, ToJson

def participantStockSafeguardsPlan : WorkerSharesAndDistributionsQuery → Plan Effect
  | .code409 x => ⟨"US:409",allWorkerStock x⟩

abbrev participantStockSafeguardsRule := readPlan participantStockSafeguardsPlan
theorem participantStockSafeguards_cases (k : String) (q : WorkerSharesAndDistributionsQuery) (v : Judgments Effect) :
    resolve (participantStockSafeguardsRule k) q = some v ↔ permits (participantStockSafeguardsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

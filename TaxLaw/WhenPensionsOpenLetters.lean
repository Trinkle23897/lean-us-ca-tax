import TaxLaw.PreexistingSalaryReductionArrangements

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive WhenPensionsOpenQuery where
  | code410 (x : EligibilityInPlan × CoverageSelection)
  | code414A (x : AutomaticPlanScope × EmployeePlan.WorkerPlan)
  deriving Repr, FromJson, ToJson

def enrollingWorkersPlan : WhenPensionsOpenQuery → Plan Effect
  | .code410 x => ⟨"US:410",participationStandards x⟩
  | .code414A x => ⟨"US:414A",automaticArrangementRows x⟩

abbrev enrollingWorkersRule := readPlan enrollingWorkersPlan
theorem enrollingWorkers_cases (k : String) (q : WhenPensionsOpenQuery) (v : Judgments Effect) :
    resolve (enrollingWorkersRule k) q = some v ↔ permits (enrollingWorkersRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

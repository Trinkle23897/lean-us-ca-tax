import TaxLaw.ProgressOnBuildingContracts

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ProgressInConstructionQuery where
  | code460 (x : ConstructionProgress)
  deriving Repr, FromJson, ToJson

def incomeOnLongContractsPlan : ProgressInConstructionQuery → Plan Effect
  | .code460 x => ⟨"US:460",contractorRules x⟩

abbrev incomeOnLongContractsRule := readPlan incomeOnLongContractsPlan
theorem incomeOnLongContracts_cases (k : String) (q : ProgressInConstructionQuery) (v : Judgments Effect) :
    resolve (incomeOnLongContractsRule k) q = some v ↔ permits (incomeOnLongContractsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

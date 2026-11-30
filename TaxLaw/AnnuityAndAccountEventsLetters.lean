import TaxLaw.ContractsAndWithdrawalsOnBothReturns

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AnnuityAndAccountEventsQuery where
  | code72 (x : PensionQuestions)
  deriving Repr, FromJson, ToJson

def annualTaxOnContractsPlan : AnnuityAndAccountEventsQuery → Plan Effect
  | .code72 x => ⟨"US:72",contractAndPlanRows x⟩

abbrev annualTaxOnContractsRule := readPlan annualTaxOnContractsPlan
theorem annualTaxOnContracts_cases (k : String) (q : AnnuityAndAccountEventsQuery) (v : Judgments Effect) :
    resolve (annualTaxOnContractsRule k) q = some v ↔ permits (annualTaxOnContractsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

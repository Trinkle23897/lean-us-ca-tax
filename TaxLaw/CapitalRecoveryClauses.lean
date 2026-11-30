import TaxLaw.AnnualCostRecovery

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CapitalRecoveryClausesFacts where
  | secUS_167 (facts : Asset167)
  | secUS_168 (facts : Return168)
  deriving Repr, ToJson, FromJson

def statutoryRecoveryPlan : CapitalRecoveryClausesFacts → Plan Effect
  | .secUS_167 x => ⟨"US:167",holder167 x⟩
  | .secUS_168 x => ⟨"US:168",rows168 x⟩

def statutoryRecoveryRule := readPlan statutoryRecoveryPlan
theorem statutoryRecovery_cases (k : String) (x : CapitalRecoveryClausesFacts) (v : Judgments Effect) :
    resolve (statutoryRecoveryRule k) x = some v ↔ permits (statutoryRecoveryRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

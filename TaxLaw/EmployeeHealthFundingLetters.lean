import TaxLaw.ReserveEligibleForBenefits

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EmployeeHealthFundingQuery where
  | code419 (x : BenefitContributions)
  | code419A (x : BenefitContributions)
  deriving Repr, FromJson, ToJson

def welfareFundingCostsPlan : EmployeeHealthFundingQuery → Plan Effect
  | .code419 x => ⟨"US:419",contributionToWelfareRows x⟩
  | .code419A x => ⟨"US:419A",reserveCapRows x⟩

abbrev welfareFundingCostsRule := readPlan welfareFundingCostsPlan
theorem welfareFundingCosts_cases (k : String) (q : EmployeeHealthFundingQuery) (v : Judgments Effect) :
    resolve (welfareFundingCostsRule k) q = some v ↔ permits (welfareFundingCostsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

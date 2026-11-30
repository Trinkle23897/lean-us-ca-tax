import TaxLaw.WorkerEarningsCoverage

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SelfEmploymentAndWagesFacts where
  | secUS_1401 (facts : EarningsYear)
  | secUS_1402 (facts : EarningsYear)
  deriving Repr, ToJson, FromJson

def annualEmploymentPlan : SelfEmploymentAndWagesFacts → Plan Effect
  | .secUS_1401 x => ⟨"US:1401",EarningsYear.taxRows x⟩
  | .secUS_1402 x => ⟨"US:1402",EarningsYear.lines x⟩

def annualEmploymentRule := readPlan annualEmploymentPlan
theorem annualEmployment_cases (k : String) (x : SelfEmploymentAndWagesFacts) (v : Judgments Effect) :
    resolve (annualEmploymentRule k) x = some v ↔ permits (annualEmploymentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw

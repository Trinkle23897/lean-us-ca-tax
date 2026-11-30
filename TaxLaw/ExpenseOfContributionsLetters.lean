import TaxLaw.StockDividendsAndPlanDeduction

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ExpenseOfContributionsQuery where
  | code404 (x : DeductionYear)
  deriving Repr, FromJson, ToJson

def sponsorsEmployeePlansPlan : ExpenseOfContributionsQuery → Plan Effect
  | .code404 x => ⟨"US:404",pensionDeductibilityRows x⟩

abbrev sponsorsEmployeePlansRule := readPlan sponsorsEmployeePlansPlan
theorem sponsorsEmployeePlans_cases (k : String) (q : ExpenseOfContributionsQuery) (v : Judgments Effect) :
    resolve (sponsorsEmployeePlansRule k) q = some v ↔ permits (sponsorsEmployeePlansRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

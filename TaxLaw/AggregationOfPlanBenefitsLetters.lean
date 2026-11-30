import TaxLaw.RestorationOfAutomaticPlanRights

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AggregationOfPlanBenefitsQuery where
  | code414 (x : EmployeeBenefitScope)
  deriving Repr, FromJson, ToJson

def pensionEmployerTermsPlan : AggregationOfPlanBenefitsQuery → Plan Effect
  | .code414 x => ⟨"US:414",employeeBenefitScopeRows x⟩

abbrev pensionEmployerTermsRule := readPlan pensionEmployerTermsPlan
theorem pensionEmployerTerms_cases (k : String) (q : AggregationOfPlanBenefitsQuery) (v : Judgments Effect) :
    resolve (pensionEmployerTermsRule k) q = some v ↔ permits (pensionEmployerTermsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

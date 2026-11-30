import TaxLaw.AssessorCountyFunding

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CountyBindingAwardsQuery where
  | tax95z31 (x : AssessorOfficeFinance)
  | tax95z35 (x : AssessorOfficeFinance)
  | tax95z60 (x : AssessmentTechnology)
  deriving Repr, FromJson, ToJson

def adminAssessorFinancingPlan : CountyBindingAwardsQuery → Plan Effect
  | .tax95z31 x => ⟨"95.31",programLoan x⟩
  | .tax95z35 x => ⟨"95.35",grantFinance x⟩
  | .tax95z60 x => ⟨"95.60",countyTechnology x⟩

abbrev adminAssessorFinancingRule := readPlan adminAssessorFinancingPlan
theorem adminAssessorFinancing_cases (k : String) (q : CountyBindingAwardsQuery) (v : Judgments Effect) :
    resolve (adminAssessorFinancingRule k) q = some v ↔ permits (adminAssessorFinancingRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

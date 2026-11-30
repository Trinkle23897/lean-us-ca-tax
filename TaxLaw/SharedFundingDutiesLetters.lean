import TaxLaw.ObligationsInSharedPlans

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SharedFundingDutiesQuery where
  | code412 (x : PlanFundingNeed)
  | code413 (x : EmployerPool)
  deriving Repr, FromJson, ToJson

def employerPensionResponsibilityPlan : SharedFundingDutiesQuery → Plan Effect
  | .code412 x => ⟨"US:412",fundingReliefRows x⟩
  | .code413 x => ⟨"US:413",sharedPlanRows x⟩

abbrev employerPensionResponsibilityRule := readPlan employerPensionResponsibilityPlan
theorem employerPensionResponsibility_cases (k : String) (q : SharedFundingDutiesQuery) (v : Judgments Effect) :
    resolve (employerPensionResponsibilityRule k) q = some v ↔ permits (employerPensionResponsibilityRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

import TaxLaw.ResearchFundingReading
import TaxLaw.LaboratoryIncomeReturns

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ResearchIssue where
  | completeResearch (q : AnnualResearchClaim)
  deriving Repr, ToJson, FromJson

def researchIncentivePlan : ResearchIssue → Plan CreditEffect
  | .completeResearch q =>
    let x := q.costs
    ⟨"US:41",paidResearchRows x ++ regularResearchRows x ++ componentResearchRows x ++
      basicResearchRows x.basic ++ consolidatedResearchRows x q.transfer ++ allocatedResearchRows q⟩

abbrev studyLimitsRule := readPlan researchIncentivePlan

theorem studyLimits_cases (k : String) (x : ResearchIssue) (v : Judgments CreditEffect) :
    resolve (studyLimitsRule k) x = some v ↔ permits (studyLimitsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw

import TaxLaw.AssessmentActivityFunding
import TaxLaw.PilotOfficeBudget
import TaxLaw.StateSupplementCountyStaff

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalValuationStaffQuery where
  | tax95z5 (x : CountyStaffBudget)
  | tax95z50 (x : CountyStaffBudget)
  deriving Repr, FromJson, ToJson

def stateCountyAssessorSupportPlan : LocalValuationStaffQuery → Plan Effect
  | .tax95z5 x => ⟨"95.5",partnershipGrantConditions x⟩
  | .tax95z50 x => ⟨"95.50",staffSupplementGrant x⟩

abbrev stateCountyAssessorSupportRule := readPlan stateCountyAssessorSupportPlan
theorem stateCountyAssessorSupport_cases (k : String) (q : LocalValuationStaffQuery) (v : Judgments Effect) :
    resolve (stateCountyAssessorSupportRule k) q = some v ↔ permits (stateCountyAssessorSupportRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

import TaxLaw.BusinessRecruitmentAwards

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive JointJobsBids where
  | tax17059z2 (x : JobsAgreement)
  | tax23689 (x : JobsAgreement)
  deriving Repr, FromJson, ToJson

def stateCompetesMilestonesPlan : JointJobsBids → Plan Effect
  | .tax17059z2 x => ⟨"17059.2",competedAnnualRows false x⟩
  | .tax23689 x => ⟨"23689",competedAnnualRows true x⟩

abbrev stateCompetesMilestonesRule := readPlan stateCompetesMilestonesPlan
theorem stateCompetesMilestones_cases (k : String) (q : JointJobsBids) (v : Judgments Effect) :
    resolve (stateCompetesMilestonesRule k) q = some v ↔ permits (stateCompetesMilestonesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

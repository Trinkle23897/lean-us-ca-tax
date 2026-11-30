import TaxLaw.RelatedInsuranceEvents

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InsuredPersonsAbroad where
  | coverage953 (x : CoveredPolicy)
  deriving Repr, FromJson, ToJson

def rpiiCoveragePlan : InsuredPersonsAbroad → Plan Effect
  | .coverage953 x => ⟨"US:953",insurer953Rows x⟩

abbrev rpiiCoverageRule := readPlan rpiiCoveragePlan
theorem rpiiCoverage_cases (k : String) (q : InsuredPersonsAbroad) (v : Judgments Effect) :
    resolve (rpiiCoverageRule k) q = some v ↔ permits (rpiiCoverageRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

import TaxLaw.StudioAndAthleticFilming

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DesignatedFilmStage where
  | tax23696 (x : TaxLaw.StateCreditLaw.SingleLLC)
  | tax23698z3 (x : StudioSeason)
  | tax17053z98z3 (x : StudioSeason)
  deriving Repr, FromJson, ToJson

def designatedStudioClaimsPlan : DesignatedFilmStage → Plan Effect
  | .tax23696 x => ⟨"23696",filmLLCRelief x⟩
  | .tax23698z3 x => ⟨"23698.3",substituteCreditRows x⟩
  | .tax17053z98z3 x => ⟨"17053.98.3",substituteCreditRows x⟩

abbrev designatedStudioClaimsRule := readPlan designatedStudioClaimsPlan
theorem designatedStudioClaims_cases (k : String) (q : DesignatedFilmStage) (v : Judgments Effect) :
    resolve (designatedStudioClaimsRule k) q = some v ↔ permits (designatedStudioClaimsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

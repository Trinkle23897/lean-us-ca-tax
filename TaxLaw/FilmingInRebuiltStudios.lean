import TaxLaw.FilmingOnCaliforniaStages

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SoundstageOrSeries where
  | tax23698 (x : LightAndCamera)
  | tax17053z98 (x : LightAndCamera)
  deriving Repr, FromJson, ToJson

def ordinaryAndStageCreditPlan : SoundstageOrSeries → Plan Effect
  | .tax23698 x => ⟨"23698",thirdScreenRows true x⟩
  | .tax17053z98 x => ⟨"17053.98",thirdScreenRows false x⟩

abbrev ordinaryAndStageCreditRule := readPlan ordinaryAndStageCreditPlan
theorem ordinaryAndStageCredit_cases (k : String) (q : SoundstageOrSeries) (v : Judgments Effect) :
    resolve (ordinaryAndStageCreditRule k) q = some v ↔ permits (ordinaryAndStageCreditRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

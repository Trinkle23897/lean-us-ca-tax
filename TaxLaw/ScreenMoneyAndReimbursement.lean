import TaxLaw.FourthFilmPrograms

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FourthYearProduction where
  | tax23698z1 (x : LightAndCamera)
  | tax17053z98z1 (x : LightAndCamera)
  deriving Repr, FromJson, ToJson

def fourthFilmProgramPlan : FourthYearProduction → Plan Effect
  | .tax23698z1 x => ⟨"23698.1",fourthScreenRows true x⟩
  | .tax17053z98z1 x => ⟨"17053.98.1",fourthScreenRows false x⟩

abbrev fourthFilmProgramRule := readPlan fourthFilmProgramPlan
theorem fourthFilmProgram_cases (k : String) (q : FourthYearProduction) (v : Judgments Effect) :
    resolve (fourthFilmProgramRule k) q = some v ↔ permits (fourthFilmProgramRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

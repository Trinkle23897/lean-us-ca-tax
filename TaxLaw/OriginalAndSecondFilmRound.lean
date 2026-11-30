import TaxLaw.PublicationOfFilmAllocations

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ClosedFilmRounds where
  | tax23685 (x : LightAndCamera)
  | tax17053z85 (x : LightAndCamera)
  | tax23695 (x : LightAndCamera)
  | tax17053z95 (x : LightAndCamera)
  deriving Repr, FromJson, ToJson

def historicalFilmAwardsPlan : ClosedFilmRounds → Plan Effect
  | .tax23685 x => ⟨"23685",firstTwoPrograms true .first x⟩
  | .tax17053z85 x => ⟨"17053.85",firstTwoPrograms false .first x⟩
  | .tax23695 x => ⟨"23695",firstTwoPrograms true .second x⟩
  | .tax17053z95 x => ⟨"17053.95",firstTwoPrograms false .second x⟩

abbrev historicalFilmAwardsRule := readPlan historicalFilmAwardsPlan
theorem historicalFilmAwards_cases (k : String) (q : ClosedFilmRounds) (v : Judgments Effect) :
    resolve (historicalFilmAwardsRule k) q = some v ↔ permits (historicalFilmAwardsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

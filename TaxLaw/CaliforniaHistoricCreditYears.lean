import TaxLaw.RankingRestorationSites

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RestorationTaxYears where
  | tax23691 (x : HistoricBuildingCosts)
  | tax17053z91 (x : HistoricBuildingCosts)
  | tax23692 (x : HistoricBuildingCosts)
  | tax17053z92 (x : HistoricBuildingCosts)
  deriving Repr, FromJson, ToJson

def twoRestorationRoundsPlan : RestorationTaxYears → Plan Effect
  | .tax23691 x => ⟨"23691",historicFirstRows true x⟩
  | .tax17053z91 x => ⟨"17053.91",historicFirstRows false x⟩
  | .tax23692 x => ⟨"23692",historicSecondRows true x⟩
  | .tax17053z92 x => ⟨"17053.92",historicSecondRows false x⟩

abbrev twoRestorationRoundsRule := readPlan twoRestorationRoundsPlan
theorem twoRestorationRounds_cases (k : String) (q : RestorationTaxYears) (v : Judgments Effect) :
    resolve (twoRestorationRoundsRule k) q = some v ↔ permits (twoRestorationRoundsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

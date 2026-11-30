import TaxLaw.ReplacementByCountyOrHazard

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive MoveOrRebuildQuery where
  | tax68 (x : Title.Displacement)
  | tax69 (x : Conditional.SameCounty)
  | tax69z3 (x : Replacement.Disaster)
  | tax69z4 (x : Replacement.Contamination)
  | tax70z5 (x : Build.Site)
  deriving Repr, FromJson, ToJson

def substituteRealtyAfterLossPlan : MoveOrRebuildQuery → Plan Effect
  | .tax68 x => ⟨"68",afterPublicTaking x⟩
  | .tax69 x => ⟨"69",afterLocalDisaster x⟩
  | .tax69z3 x => ⟨"69.3",receivingCountyRules x⟩
  | .tax69z4 x => ⟨"69.4",displacedByHazard x⟩
  | .tax70z5 x => ⟨"70.5",reconstructionAtSite x⟩

abbrev substituteRealtyAfterLossRule := readPlan substituteRealtyAfterLossPlan
theorem substituteRealtyAfterLoss_cases (k : String) (q : MoveOrRebuildQuery) (v : Judgments Effect) :
    resolve (substituteRealtyAfterLossRule k) q = some v ↔ permits (substituteRealtyAfterLossRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw

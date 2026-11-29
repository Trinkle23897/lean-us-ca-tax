import TaxLaw.VirginReturn
namespace TaxLaw.ForeignCases
open Lean

inductive Task where
  | taxScholar (facts : International.Scholar)
  | exitReturn (facts : International.Departing)
  | foreignBranch (facts : International.Branch)
  | carry1116 (facts : International.UsedCredit)
  | housing2555 (facts : International.Employee25)
  | islandTests (facts : International.IslandTest)
  | islands8689 (facts : International.VisitorVI)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | taxScholar (r : International.Visits)
  | exitReturn (r : International.ExitItems)
  | foreignBranch (r : International.CombinedBranch)
  | carry1116 (r : International.AllowedCredit)
  | housing2555 (r : International.EarnedAndTaxes)
  | islandTests (r : International.TerritoryResult)
  | islands8689 (r : International.AllocatedVI)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .taxScholar q => toJson q
    | .exitReturn q => toJson q
    | .foreignBranch q => toJson q
    | .carry1116 q => toJson q
    | .housing2555 q => toJson q
    | .islandTests q => toJson q
    | .islands8689 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .taxScholar x => return .taxScholar (← International.visitBoth x)
  | .exitReturn x => return .exitReturn (← International.lossYear x)
  | .foreignBranch x => return .foreignBranch (← International.corporateBranch x)
  | .carry1116 x => return .carry1116 (← International.checkPayment x)
  | .housing2555 x => return .housing2555 (← International.payCitizen x)
  | .islandTests x => return .islandTests (← International.islandCheck x)
  | .islands8689 x => return .islands8689 (← International.visitorVI x)
end TaxLaw.ForeignCases

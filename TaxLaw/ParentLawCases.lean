import TaxLaw.FamilyImposition
namespace TaxLaw.ParentLawCases
open Lean

inductive Task where
  | twoParents (facts : ParentLaw.FamilyYear)
  | textParent (facts : ParentLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | twoParents (r : ParentLaw.Report)
  | textParent (r : ParentLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .twoParents q => toJson q
    | .textParent q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .twoParents x => return .twoParents (← ParentLaw.twoParents x)
  | .textParent x => return .textParent (ParentLaw.consequence x)
end TaxLaw.ParentLawCases

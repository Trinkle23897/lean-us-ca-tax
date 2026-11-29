import TaxLaw.BoardOpinions
namespace TaxLaw.ConstructionCases
open Lean

inductive Task where
  | localRemit (facts : Construction.LocalCash)
  | precedent40 (facts : Construction.Matter)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | localRemit (r : Construction.ForwardResult)
  | precedent40 (r : Construction.Review)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .localRemit q => toJson q
    | .precedent40 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .localRemit x => return .localRemit (← Construction.cash x)
  | .precedent40 x => return .precedent40 (← Construction.requirements x)
end TaxLaw.ConstructionCases

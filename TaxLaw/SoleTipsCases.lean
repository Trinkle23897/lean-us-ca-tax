import TaxLaw.TipReturn
namespace TaxLaw.SoleTipsCases
open Lean

inductive Task where
  | selfTips (facts : SoleTips.Trade)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | selfTips (r : SoleTips.Joint)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .selfTips q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .selfTips x => return .selfTips (← SoleTips.file x)
end TaxLaw.SoleTipsCases

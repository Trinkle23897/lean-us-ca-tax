import TaxLaw.SingleDecisionsRecordedFuelFrom7318Examples
namespace TaxLaw.SingleDecisionsRecordedFuelFrom7318LawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedFuelFrom7318 (facts : SingleDecisionsRecordedFuelFrom7318Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedFuelFrom7318 (r : SingleDecisionsRecordedFuelFrom7318Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedFuelFrom7318 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedFuelFrom7318 x => return .textSingleDecisionsRecordedFuelFrom7318 (SingleDecisionsRecordedFuelFrom7318Law.consequence x)
end TaxLaw.SingleDecisionsRecordedFuelFrom7318LawCases

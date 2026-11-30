import TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Examples
namespace TaxLaw.SingleDecisionsRecordedSurchargesFrom46027LawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedSurchargesFrom46027 (facts : SingleDecisionsRecordedSurchargesFrom46027Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedSurchargesFrom46027 (r : SingleDecisionsRecordedSurchargesFrom46027Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedSurchargesFrom46027 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedSurchargesFrom46027 x => return .textSingleDecisionsRecordedSurchargesFrom46027 (SingleDecisionsRecordedSurchargesFrom46027Law.consequence x)
end TaxLaw.SingleDecisionsRecordedSurchargesFrom46027LawCases

import TaxLaw.SingleDecisionsRecordedTransportFrom11315Examples
namespace TaxLaw.SingleDecisionsRecordedTransportFrom11315LawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedTransportFrom11315 (facts : SingleDecisionsRecordedTransportFrom11315Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedTransportFrom11315 (r : SingleDecisionsRecordedTransportFrom11315Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedTransportFrom11315 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedTransportFrom11315 x => return .textSingleDecisionsRecordedTransportFrom11315 (SingleDecisionsRecordedTransportFrom11315Law.consequence x)
end TaxLaw.SingleDecisionsRecordedTransportFrom11315LawCases

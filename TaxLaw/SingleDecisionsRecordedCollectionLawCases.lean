import TaxLaw.SingleDecisionsRecordedCollectionExamples
namespace TaxLaw.SingleDecisionsRecordedCollectionLawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedCollection (facts : SingleDecisionsRecordedCollectionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedCollection (r : SingleDecisionsRecordedCollectionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedCollection q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedCollection x => return .textSingleDecisionsRecordedCollection (SingleDecisionsRecordedCollectionLaw.consequence x)
end TaxLaw.SingleDecisionsRecordedCollectionLawCases

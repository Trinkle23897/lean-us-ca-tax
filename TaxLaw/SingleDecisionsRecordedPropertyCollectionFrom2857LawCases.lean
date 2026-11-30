import TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Examples
namespace TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857LawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedPropertyCollectionFrom2857 (facts : SingleDecisionsRecordedPropertyCollectionFrom2857Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedPropertyCollectionFrom2857 (r : SingleDecisionsRecordedPropertyCollectionFrom2857Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedPropertyCollectionFrom2857 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedPropertyCollectionFrom2857 x => return .textSingleDecisionsRecordedPropertyCollectionFrom2857 (SingleDecisionsRecordedPropertyCollectionFrom2857Law.consequence x)
end TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857LawCases

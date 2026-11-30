import TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Examples
namespace TaxLaw.SingleDecisionsRecordedLevyFrom2263_2LawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedLevyFrom2263_2 (facts : SingleDecisionsRecordedLevyFrom2263_2Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedLevyFrom2263_2 (r : SingleDecisionsRecordedLevyFrom2263_2Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedLevyFrom2263_2 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedLevyFrom2263_2 x => return .textSingleDecisionsRecordedLevyFrom2263_2 (SingleDecisionsRecordedLevyFrom2263_2Law.consequence x)
end TaxLaw.SingleDecisionsRecordedLevyFrom2263_2LawCases

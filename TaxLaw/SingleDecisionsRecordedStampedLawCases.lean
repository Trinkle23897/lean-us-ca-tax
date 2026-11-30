import TaxLaw.SingleDecisionsRecordedStampedExamples
namespace TaxLaw.SingleDecisionsRecordedStampedLawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedStamped (facts : SingleDecisionsRecordedStampedLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedStamped (r : SingleDecisionsRecordedStampedLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedStamped q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedStamped x => return .textSingleDecisionsRecordedStamped (SingleDecisionsRecordedStampedLaw.consequence x)
end TaxLaw.SingleDecisionsRecordedStampedLawCases

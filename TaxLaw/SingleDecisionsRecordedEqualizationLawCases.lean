import TaxLaw.SingleDecisionsRecordedEqualizationExamples
namespace TaxLaw.SingleDecisionsRecordedEqualizationLawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedEqualization (facts : SingleDecisionsRecordedEqualizationLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedEqualization (r : SingleDecisionsRecordedEqualizationLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedEqualization q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedEqualization x => return .textSingleDecisionsRecordedEqualization (SingleDecisionsRecordedEqualizationLaw.consequence x)
end TaxLaw.SingleDecisionsRecordedEqualizationLawCases
